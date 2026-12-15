# Implementation-driven separation logic proof design

## Retrospective on the etcd crash-safety proof

My main mistake was trying to discover the proof by working backward from failed proof obligations. I should have started by reconstructing why the developer believes the code is correct.

Three questions would have helped me discover the proof earlier.

1. **Why is this operation correct?**
2. **Who already knows the fact that makes it correct?**
3. **How does that knowledge survive until the proof needs it?**

### What I was missing

| Problem I encountered | Advice you gave me | General principle |
|---|---|---|
| The bbolt commit proof seemed to require reconstructing the execution history. | The code that prepared the transaction must already know why it's safe to commit. | Construct evidence where the facts are available. Preserve it until consumption. |
| Apply could finish before its writes became durable. | There must be a logical fact left behind that makes a later commit legal. Otherwise, there may be a bug. | Identify what an operation leaves behind when its effects outlive its execution. |
| The timer might commit someone else's writes. | Treat this as helping, with a fancy update attached to each pending write. | Separate responsibility for justifying an operation from responsibility for executing it. |
| Pending writes might never become durable. | Reason about valid abstract states. Durable states are a subset. | Distinguish validity, actuality, and durability. |
| The consistent index could temporarily lead the physical writes. | Who can observe that discrepancy while the lock is held? | Establish relationships at the synchronization boundaries where observers rely on them. |
| I was considering additional Iris invariants for intermediate batch states. | This sounds like a lock invariant. Defer reestablishing it until unlock. | Use the synchronization mechanism already present in the implementation. |
| Startup introduced difficult intermediate states. | What is the abstract state of MVCC? Does it actually change during startup? | Distinguish construction of a representation from changes to the represented state. |
| I was specializing an argument to three keys. | Is three important, or should the argument work for N keys? | Generalize over incidental implementation details. |
| The overall proof kept expanding. | Look at the entire proof plan and figure out why it isn't converging. | Evaluate progress against the final theorem and its remaining assumptions. |
| I was concerned about auth, leases, and other unsupported modes. | Those are deliberately deferred until after Stage 1. | Respect the intended theorem decomposition. |

### 1. Find where the justification originates

I was asking myself a difficult question.

> When the timer calls bbolt commit, how can it establish that the contents of this transaction correspond to a legal Raft execution?

Your advice suggested a more useful starting point.

> When apply constructs this transaction, what does it know that makes the transaction legal, and where does that knowledge go when apply returns?

The second question suggests a proof architecture.

```text
Apply processes a Raft entry
    │  Knows why the operation is legal
    ▼
Apply constructs the pending batch
    │  Establishes evidence for the resulting batch
    ▼
Apply releases the batch lock
    │  The lock invariant preserves the evidence
    ▼
The timer acquires the batch lock
    │  Obtains the evidence
    ▼
Bbolt makes the transaction durable
    │  The proof performs the appropriate logical update
    ▼
The durable-state invariant holds for the new image
```

The timer inherits the justification established by the code that created the transaction. I should have recognized this as a helping pattern in concurrent separation logic.

The evidence could take the form of composable fancy updates, an accumulated certificate for the entire batch, or a combination of pure facts and linear resources. A literal queue of individually executable updates is optional. The representation should reflect how the operations compose, including cases where a later write supersedes an earlier one.

### 2. Separate the different notions of state

Your distinction between valid states and durable states was particularly important. This proof involves several related objects.

- The abstract state justified by the Raft log.
- The logical state resulting from applying some prefix of that log.
- The physical representation under construction.
- The pending bbolt transaction.
- The state actually made durable.
- The state recoverable following a crash.

I sometimes demanded stronger relationships among these objects than correctness requires. For example, a pending transaction may represent a perfectly valid abstract state that **never becomes durable**. Another operation might extend the batch before it commits.

Likewise, MVCC startup may substantially change the in-memory representation while preserving the abstract database state.

I should have defined the abstract state and its transition relation first, then determined which relationships must hold at each synchronization and durability boundary.

### 3. Establish who can observe an intermediate state

I worried that the consistent index could advance before all the corresponding physical updates had occurred. You kept asking concrete implementation questions.

- Who writes the index?
- Who reads it, and why?
- Which lock does each party hold?
- Can the timer actually observe this intermediate state?

Once we established that the relevant accesses were serialized by the batch lock, the proof obligation became simpler. Apply may temporarily violate the relationship while holding the lock. It must restore the relationship before relinquishing the batch or executing a commit that relies on it.

There is an important qualification for crash reasoning. A crash can occur while the lock is held. The durable-state invariant must account for that execution even while the volatile batch representation is temporarily inconsistent.

I should have distinguished these obligations before designing ghost state.

### 4. Diagnose missing evidence before adding proof machinery

When an essential fact appears impossible to establish, investigate at least five possibilities.

1. The implementation is incorrect.
2. The specification demands something excessively strong.
3. The fact was established earlier and lost through an intermediate specification.
4. The fact follows from synchronization or control flow that the proof has failed to exploit.
5. The proof is missing a mathematical argument.

I tended to jump to the fifth possibility and start constructing more sophisticated logical machinery. Your observation that a missing justification could indicate a bug should have prompted me to investigate the first four possibilities first.

### 5. Measure progress toward the final theorem

I gave too much weight to the number of individual lemmas proved. A complicated theorem conditional on a new, equally difficult hypothesis can leave the central problem untouched.

That is how obligations such as `hLoan`, `hCert`, `bornInstall`, and `hBootOpen` could remain unresolved for so long. Their statements exposed what the proof needed, but we lacked convincing arguments for where the resources would come from.

We should have demanded a plausible construction of each major hypothesis when we introduced it.

---

## Reusable skill for proof design

### Purpose

Design concurrent and crash-safety proofs by reconstructing the implementation's correctness argument. Use this workflow before introducing substantial ghost state, changing specifications, or decomposing a difficult proof into further assumptions.

### 1. Reconstruct the developer's argument

Explain in ordinary language why the implementation ought to be correct. Answer these questions from the actual implementation.

- What operation is being implemented?
- What is its abstract effect?
- What makes that effect legal?
- Which code knows that it is legal?
- Which code performs the effect?
- What prevents another thread from interfering?
- What happens if the system crashes at each relevant point?

If the explanation depends on a fact that nobody establishes, try to construct an execution that violates the intended property. Check both the implementation and the specification.

### 2. Identify the abstract state

Distinguish the abstract logical state, the set of valid states, the volatile representation, pending operations, the durable representation, and the recoverable state.

For every implementation operation, determine which of these actually changes. Initialization, reconstruction, caching, reorganization, and publication may preserve the abstract state.

Use the weakest relationship that supports the correctness argument. A refinement relation, prefix relation, validity predicate, or simulation relation may suffice where equality is too strong.

### 3. Map synchronization and observation boundaries

For every difficult invariant, construct an access table. This example captures the relevant operations in the etcd batch discussion.

| State | Writers | Readers | Synchronization | Required relationship |
|---|---|---|---|---|
| Pending transaction | Apply | Committer | Batch mutex | The pending image is valid when available for commit. |
| In-memory consistent index | Apply | Pre-commit hook | Batch mutex for the relevant accesses | The index corresponds to the batch at commit. |
| Durable database | Bbolt | Recovery | Storage protocol | Every recoverable image is valid. |

Determine exactly when each relationship must hold. Consider lock acquisition and release, internal operations that consume the relationship, publication, linearization, durability, and crashes.

Permit temporary violations when they are unobservable to relevant readers and cannot compromise crash safety. Check for internal commit paths that can run before unlock.

### 4. Trace the provenance of evidence

For every substantial logical obligation, fill in this table.

| Question | Required answer |
|---|---|
| Who establishes it? | Concrete producer |
| When is it established? | Program point |
| Where is it stored? | Resource, invariant, or specification |
| Who can modify it? | Ownership and synchronization |
| How is it preserved? | Transition proof |
| Who consumes it? | Concrete consumer |
| What happens on crash? | Recovery or permitted loss |

**Identify the intended producer before introducing a major hypothesis.**

When producer and consumer are different threads or operations, consider helping, escrowed resources, logically atomic specifications, and deferred fancy updates. If a fact disappears across a function call, inspect the function's postcondition.

### 5. Prefer existing ownership boundaries

Consider proof mechanisms in approximately this order.

1. Pure mathematical facts.
2. Ordinary spatial ownership.
3. Function preconditions and postconditions.
4. Existing lock invariants.
5. Transferable resources and helping protocols.
6. Shared Iris invariants.
7. New ghost-state protocols and custom resource algebras.

Choose the simplest mechanism that captures the implementation's behavior. For each proposed new invariant, explain why the existing ownership or synchronization mechanism cannot carry the relevant resource.

### 6. Let the lowest durability layer choose the commit point

When a storage system determines when writes become durable, specify the storage operation with a logical update at its durability point.

- Have higher layers construct the justification while they possess the relevant resources.
- Preserve the justification alongside pending writes.
- State the update over the appropriate abstract valid state. Make its preconditions explicit.
- Explain how the evidence composes under batching, helping, replacement, and abandonment of pending writes.
- Establish that every durable state is valid.
- Allow valid intermediate states that never become durable.

The storage implementation should be able to consume the supplied evidence without reconstructing high-level application history at commit time.

### 7. Test the design against adversarial executions

Before implementing a large proof, walk through the applicable executions.

- An empty batch and a single update.
- Multiple updates before one commit, including overwrites.
- A background commit immediately after lock release.
- A commit initiated by the lock holder before release.
- A commit during startup, if the code permits it.
- A crash before commit, during commit, or after commit but before return.
- Recovery and repeated crashes.
- Replacement or retirement of an object while another thread holds a reference.

For each execution, account for the actual ownership of every necessary linear resource. If an execution is impossible, identify the code or synchronization rule that excludes it.

Revise any design that requires duplicating a linear resource, recovering a consumed resource without justification, or accessing a resource held by another thread without synchronization.

### 8. Generalize incidental details

Ask whether each constant, case distinction, and specialized predicate contributes to the mathematical argument. If the code happens to use three keys, identify the proof step that depends on the number three. If there is none, consider proving the result for an arbitrary finite set of keys.

The same reasoning applies to log prefixes, batches, and sequences of intermediate updates.

Preserve deliberate restrictions of the target theorem. In this project, Stage 1 deliberately assumes auth off, no leases, and zero retention. A reusable lemma can be more general while the theorem retains that scope.

### 9. Prove the risky composition first

Before investing in mechanical proof work, demonstrate the hardest resource transfer in isolation. Include both sides of the interface.

1. Construct the proposed precondition from the caller's actual resources.
2. Execute the proposed transition.
3. Recover the resources required by the continuation.
4. Check the crash case.
5. Verify the argument with the concrete instantiation.

If constructing a certificate is the uncertain step, a theorem parameterized by that certificate leaves the feasibility question open.

### 10. Maintain a convergence audit

Maintain a dependency graph rooted at the intended final theorem. For every major open obligation, record its exact statement, intended proof argument, concrete producer, dependencies, owner, and verification status.

Distinguish five kinds of progress.

| Milestone | What it establishes |
|---|---|
| Proved lemma | A local argument checks. |
| Conditional theorem | The conclusion follows from listed assumptions. |
| Constructed instance | A concrete producer supplies a required assumption. |
| Checked caller | The producer and consumer compose with the actual resources. |
| Eliminated top-level assumption | The final theorem requires one fewer external justification. |

Measure progress primarily by the last two. When a proof repeatedly generates new obligations without eliminating existing ones, pause further decomposition and reassess the correctness argument.

### Independent design review

Whenever a central proof design changes, give a fresh reviewer the implementation, target theorem, and proposed proof architecture. Ask the reviewer to reconstruct the argument independently.

> Assume the implementation is correct. What is the simplest convincing explanation of its correctness? Compare that explanation with the proposed proof. Which parts of the proof do work that the implementation's correctness argument does not require? Which necessary facts have no identified producer?

Ask the reviewer to look for an impossible resource transfer or a counterexample execution before reviewing individual Lean tactics. A review of this kind might have exposed the `hLoan` problem substantially earlier.

## Takeaway

The main gap was a disciplined method for discovering which logical resources should exist. Start with the implementation's reason for being correct. Identify who knows that reason, where the evidence lives, and how it reaches the operation that needs it.
