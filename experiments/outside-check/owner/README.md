# A check of StreamLog by another model

StreamLog's code, its tests and its proofs were written by models of one family, on the decisions of the specification's author. What they all misread together, none of their own checks can show. This package lets a model of **another** family check them, from the text of the specification alone. A person can use it just as well.

| Folder | What it is |
| --- | --- |
| `model/` | everything that the other model gets, and nothing else |
| `control/` | the same as Part 1, but **without the specification**, for a control |
| `owner/` | for you: the evaluation and the key. **The other model must never see this folder** |

## The four parts

| | The model writes | What it can show |
| --- | --- | --- |
| **1** | a type checker from the text | whether our checker accepts and refuses what the text says: 1,000 hidden programs |
| **2** | a reference machine from the text | whether our reference machine allows exactly the runs of the text: 300 hidden programs, each with all its traces. **The most important part**, since all our machines are held to this one |
| **3** | small test programs for the sentences of the text | faults in places that our own tests never had in mind |
| **4** | a comparison of the Lean definitions and theorems with the text | whether the proofs speak of the right thing. 13 errors were planted, so you see how much the reader notices |

Each part stands alone. Begin with Part 1: it is the smallest, and shows whether everything works. If there is time for one part only, take Part 2.

## How to do it

1. **Copy `model/` to a new, empty place**, for example `~/outside-check/run1`. Not within the StreamLog folder, and not together with `owner/`.
2. **Start the other model there**, in a tool that can read files, write files and run Python. Give it a fresh session. If you can, switch off its access to the web: StreamLog is public, and a model that looks at our code no longer checks it.
3. **Say this**, with the number of the part; a new session for each part:

   > Read START.md in this folder, and then part1/TASK.md. Do what they say, completely. The files in this folder are your only source: do not search the web and do not look for the project elsewhere on this computer.

   The specification has about 95,000 words. If the model stops early or says that it has done enough, say: *"Go on until everything that TASK.md asks for is there."* Do not help it with the contents, even if you know the answer.
4. **Evaluate** (Python 3.10 or later; a few minutes):

   ```sh
   python3 owner/evaluate.py ~/outside-check/run1 name-of-the-model
   ```

   It writes `owner/report-name-of-the-model.md` and lists of the disputed cases.
5. **A control** is worth the trouble: the same model, a fresh session, `control/` instead of `model/`, Part 1 only. If it does nearly as well without the specification, then the agreement in Part 1 says little.

The evaluation runs the programs that the model wrote, on your computer. It refuses those that load other modules than they need, write files or start something. That helps against carelessness, not against malice. Read them first, or run the evaluation in a container, if you do not trust the model.

## How to read the result

These rules were written before anybody had used the package.

- **A difference is not yet a fault.** It may be ours, the model's, or the specification's, where it is open. The text decides, and somebody has to read it. The disputed cases are listed with both sides' reasons.
- **Part 1**: the same verdict on 99 % or more supports that the text determines the verdicts; 95 to 99 % supports it in part; less speaks against it, or the model's checker is unfinished.
- **Part 2**: the same, for the programs with exactly the same traces. The evaluation has three sets: the required cases, 300 hidden programs, and since 2 January 2027 further ones whose traces are proven, with names inside of messages and values, and the cases S1 to S5 with their inputs, which are missing in `model/`. Look first at those where *the model has more traces*: we might forbid something that the text allows, or never try it. And then where it has fewer.
- **Part 3**: every test that comes out otherwise is either a fault of ours, a wrong expectation, or an open place in the text. All three are worth knowing.
- **Part 4**: if fewer than 8 of the 13 planted errors are found, its silence about the rest says little.
- **Agreement is no proof.** Models of different families learn from much the same texts, and make some of the same mistakes.
- All of it counts, also what does not please us. A run is not repeated until it does.

Give the folder of the run to the session that works on StreamLog, if you want the disputes prepared for you: each with the paragraph that decides it. Where the text is open, you decide.

## If the judge does not start

`owner/bin/streamlog-judge` runs the tests of Part 3. It is built for macOS on Apple silicon. Elsewhere build it in a clone of StreamLog, at the commit that stands in `owner/VERSION.txt`, with `cargo build --release -p lowering`, and copy `target/release/lowering` to this place.
