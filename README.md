# lasso

A workbench for JavaScript regular expressions, with its own step-by-step regex engine.
- Write a pattern and see matches and capture groups highlighted live.
- Read a plain-English explanation and a railroad diagram of the pattern.
- Step through the match one instruction at a time, watching every backtrack.
- Find out whether the pattern is vulnerable to catastrophic backtracking (ReDoS) before it reaches a server.

No install, no dependencies, no build step: plain HTML, CSS and JavaScript modules.

## Run it

```
npm start
```

Then open http://127.0.0.1:8797 (any static file server works).

```
npm test
```

## What it does

- **Matches:** every match and capture group, highlighted in the text (each group in its own colour, also used in the pattern and tables). Click a match to select it.
- **Explain:** the pattern as an indented plain-English outline. Hovering a line highlights the part of the pattern it describes.
- **Diagram:** a railroad diagram of every path through the pattern. Loops repeat, bypasses skip, groups and lookarounds are boxed.
- **Debug:** runs the match on the lasso engine and records every step. Scrub, play or step through it, and jump to the next backtrack. Each step shows:
  - the pattern part being tried and the text consumed so far;
  - the capture groups at that moment and the depth of the backtrack stack;
  - the compiled bytecode with the current instruction highlighted.
- **Safety:** finds the shapes that cause catastrophic backtracking, then measures them:
  - **Shapes:** nested repetition like `(a+)+`, overlapping alternatives inside a loop like `(a|aa)+`, and adjacent repetitions that eat the same characters like `\d+\d+`.
  - **Measurement:** each suspicion is tested by running attack strings of growing length on the lasso engine and charting the work. The verdict (safe, polynomial or exponential) comes from what was measured, not from the shape alone.
  - **Your own test:** you can measure your own attack string, or send the generated one to the browser's engine to watch it stall.
- **Replace:** live replacement with `$1`, `$<name>`, `$&` and friends.
- **Tests:** keep a list of strings that must match, must not match, or must match whole, and see them pass or fail as you edit.
- **Code:** the pattern for JavaScript, Python, Go and Java, with warnings where those languages differ. Examples: Python needs `(?P<name>…)` and fixed-width lookbehind, and Go's RE2 has no lookarounds or back-references.
- **Library:** 17 ready-made patterns (email, URL, IPv4, ISO date, UUID, SemVer, log lines, prices, Unicode words…), including three deliberately dangerous ones to explore in the Safety tab.
- **Share** links contain the pattern, flags and test text. Light and dark themes; everything autosaves.

## Two engines, kept honest

The matches you see come from your browser's own `RegExp`, run inside a Web Worker. A catastrophic pattern can spin for minutes inside one `exec()` call and nothing can interrupt it there, so lasso terminates the worker after 1.5 seconds. The page never freezes.

The debugger, explanations and ReDoS measurements use the **lasso engine** (`src/parse.js`, `src/vm.js`).

- **Compiler:** the parser turns the pattern into a syntax tree, and the compiler turns that into bytecode (split, jump, char, class, save, assert, lookaround, back-reference).
- **Machine:** a backtracking machine runs the bytecode with an explicit stack, so every step can be counted, traced and replayed.
- **Spec behaviour it follows:**
  - captures reset on each loop iteration;
  - empty loop iterations are rejected;
  - lookarounds are atomic, and lookbehind matches right to left;
  - case folding is ECMAScript's;
  - the web-compatibility (Annex B) syntax rules apply without the `u` flag.

The status bar continuously checks that both engines find exactly the same matches and groups on the current text.

**Differential testing against V8.** lasso was tested on randomly generated patterns: alternation, groups, named groups, every quantifier (greedy and lazy), lookahead and lookbehind, back-references, anchors, word boundaries and character classes, under random combinations of the `i m s u y` flags.

- **Scale:** 600,000 pattern-and-input comparisons, with zero mismatches in matches or captured groups.
- **V8 behaviours discovered and now matched:**
  - In `u` mode, after a *failed* attempt V8 advances one code unit, not one code point, so `/\B/gu` can match between the two halves of an emoji.
  - V8 never lets an atom or lookbehind read half of a surrogate pair from the middle.

## Tests

6 tests, all passing:

- **Differential:** about 18,000 random pattern/input comparisons against V8 per run.
- **Spec edge cases:** includes the ECMAScript specification's own examples, such as `(z)((a+)?(b+)?(c))*` and `(?<=(\d+)(\d+))$`.
- **Syntax errors:** reported at the right position, and lasso rejects exactly what V8 rejects.
- **Tracing:** steps, backtracks, traces and the disassembler.
- **ReDoS:** the analysis must call `^(a+)+$`, `^(\w+\s?)*$` and `^(a|aa)+$` exponential and `^\d+\d+x$` polynomial, and must call `^[a-z]+$`, `^(a+b)+$` and `\d{4}-\d{2}` linear.
- **Explanations:** the plain-English output reads correctly.

## Limits

- The lasso engine does not support the `v` flag or inline modifiers like `(?i:…)`. For those patterns, matching still works through the browser's engine, but the debugger, diagram and safety analysis are unavailable (lasso says so).
- Case folding with `u` + `i` uses the browser's case mappings rather than a full Unicode CaseFolding table. It is exact for ASCII and the well-known special cases (ſ, K, ς, ẞ).
- The ReDoS measurement times one match attempt at position 0. A real unanchored search retries at every position, which multiplies the work by up to the input length.
