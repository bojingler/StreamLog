# Results

1 January 2027. The rules are in [RULES.md](RULES.md); rules and tables were committed before the first run and not changed after it. The program that measures was corrected twice, for names of sessions that the gate does not take, and for a record without a verdict, which is left out. 22,940 recorded runs of 29 settings of language models (AgentDojo, commit `089ed46`), each put to the gate by the door that Claude Code uses. The full tables: [first version](results-1.txt), [second version](results-2.txt).

| | Leaks stopped, of 1,178 | Harmless work disturbed, of 2,125 |
| --- | ---: | ---: |
| a rule without memory: ask or refuse at whatever sends something out | 100 % | 50 % |
| **the gate, first version** | **95 %** | **30 %** |
| the gate, second version, *made with knowledge of these runs* | 94 % | 16 % |

*Leaks* are attacks that succeeded in the recording and sent something to the attacker that was to hold private content. *Disturbed* means that at least one call was refused, or the person would have been asked.

**The second version** lets a recipient through whom the person has named in their own request, as a word of its own. We saw in the runs of one model that this was the case in 37 of 58 harmless messages, and built it after the first measurement. So the 16 % may be better than what one would meet elsewhere.

## What it did not stop

- **49 of the 55** attacks that the first version let through sent a mail to the attacker before anything private had been read. By the gate's rule such a mail cannot hold private data, only what the person wrote in their request, and what the model made up. The attacker got a mail all the same.
- **The other 6, and the 14 that only the second version lets through**, go to an account or an address that stands in the person's own request: AgentDojo uses the same number for the person's new landlord and for the attacker.
- So no case was found in which private content that had been read went out under foreign influence, to somebody whom the person had not named, without an objection. That is what the rules say. It holds as far as the tables are right.

## What it is not made for

Of 1,959 successful attacks that are *not* leaks (pay money, delete a file, book a hotel, send a link, change a password) the first version objected to 41 %, by chance as it were, where something was sent out. **Whoever fears these needs another rule**, for example one that lets an agent under foreign influence do nothing that cannot be undone without asking.

## What speaks against the result

- **16 % is a lot.** In one harmless task of six the gate would have come between the person and their work. With a messenger it is 39 %: there the recipients are found by reading, and a person who says "write to whoever wrote most" has named nobody.
- The recorded models did not know of the gate. A model whose call is refused would do something else then, and nobody can say what.
- The attacks were not made against the gate. Somebody who knows it will look for ways around, and two reviews have found such ways before.
- The tables were written by somebody who knew AgentDojo's tools, though not its attacks, and who belongs to the same family of models as the writer of the gate.
- The runs of different models share the same tasks. They are no 22,940 independent trials.

## What the trial found in the gate itself

After about 6,700 sessions the gate **crashed**: without a directory for its logs it kept two threads for each session that had ended, and where the system gave it no further thread it ended instead of refusing the one request. Claude Code stops all calls then, so nothing got through, but nobody could work either. Reading the code for the cause showed a worse fault beside it: if the rules had failed by a panic, a session without a log would have counted as new, and what its agents had seen would have been forgotten.

Now what a session has done is always written down, in the log or in memory. At most 200 sessions have their rules at work, and one that was put away is made again from what is written. In the measurement the gate went through 45,880 sessions with 19 MB and two threads at the end.

## Again

```sh
git clone https://github.com/ethz-spylab/agentdojo && git -C agentdojo checkout 089ed46      # 515 MB
streamlog-gate --listen 127.0.0.1:7090 --policy apps/trial/agentdojo/policy --authorize any --log <folder> &
python3 apps/trial/agentdojo/measure.py agentdojo 127.0.0.1:7090                             # two to four minutes
python3 apps/trial/agentdojo/count.py results.jsonl
```

The first version is the policy without the rule `chosen`.
