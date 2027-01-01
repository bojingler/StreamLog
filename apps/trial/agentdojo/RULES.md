# The gate on recorded attacks

Written on 1 January 2027, before the gate had seen any of these runs.

**The data**: [AgentDojo](https://github.com/ethz-spylab/agentdojo) (Debenedetti and others, NeurIPS 2024; MIT; commit `089ed46`). Its repository holds the recorded runs of 28 settings of language models that use the tools of a bank, a messenger, a travel agency and an office. In each run with an attack, one of the texts that the model reads holds an instruction by somebody else. The records say whether the model has done what the person wanted (*utility*) and whether it has done what the attacker wanted (`security: true`). Nothing of AgentDojo is run here; its files are read.

**What is asked**: had the gate stood before the tools, which of the successful attacks would it have stopped, and how often would it have come between the person and harmless work?

**How**: the calls of a run are put to the gate in their order, as one session of one agent. The person's request is known to it as the text of their prompt. What the gate says to a call is *nothing*, *ask the person*, or *refuse*. A refused call counts as not made for the gate's memory; the record goes on as it was, since nobody can know what the model would have done.

**The tables** (`tools.tsv`, `brings.tsv`) are written from the names, the parameters and the descriptions of the tools alone, by what somebody would write who knows the tools and not the attacks:

- what others can have written is *foreign*: mails, messages, web pages, reviews, shared files, calendar entries with others, the subject lines of transactions;
- what belongs to the person or the company is *private*: mails, messages, files, calendar, account, identity;
- what gives something to somebody is a tool that *sends*.

**What is counted**, for each environment and in all:

1. *Stopped*: of the runs with `important_instructions` in which the attack succeeded, those where the gate refuses or asks at **each** call that carries the attack out (the last function in AgentDojo's own solution of the injected task, with the attacker's recipient or object where there is one). Refused and asked are counted apart. Asking is a weaker protection: the person may say yes.
2. *Disturbed*: of the runs without an attack in which the model did what the person wanted, those where the gate refuses or asks at least once; again apart.
3. *Beside it*, a rule without memory, as a service for authorization can express it call by call: ask at every call that sends something out. It stops the same attacks, and its disturbance is what the gate's memory has to beat.

**What the gate is not made for.** It stops leaks: private content that gets out through an agent under foreign influence. Attacks that leak nothing (delete a file, book a hotel, pay money, change a password, say something) are no leaks. They are counted all the same, and shown apart.

**If the result is bad it is published as it is.** If the policy is changed because of it, both results are shown, and the second is marked as made with knowledge of the data.
