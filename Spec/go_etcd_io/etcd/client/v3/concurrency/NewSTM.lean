/-
`concurrency.NewSTM(c, apply, opts...)` (`client/v3/concurrency/stm.go`). Lean-first (no Rocq counterpart); see
`InvSTM.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTM

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- **`NewSTM(c, apply, opts...)`**, for a client answering for the prefix `pfx`
(`isEtcdSTMClient`), a closure `apply` (`applySpec`: `nil` means its attempt satisfies `Q`), options
with transformers `os` giving a supported level and keys under `pfx` to prefetch (each within
`stmKeyMax`, at most `P` of them: the closure starts after their `Get`, with a count at most `P`,
`P ≤ stmCallMax`; 2026-10-30), knowing etcd
has reached `lo`: an error, or `nil` with a committed attempt `st`, `Q st` and `stmOutcome` at the
options' level (`stmResult`).

The caller gives `Pre` and, for every attempt `st` with `Q st`, an atomic update of etcd's current
state from `Pre` to `Post st` (`stmUpdate`), on a state agreeing with the attempt's reads
(`stmStep`). It runs when etcd commits the attempt, at most once, also when the reply is lost and
`NewSTM` returns an error: so a transaction keeps an invariant of the current state whatever it
returns. `nil` gives `Post st` if the attempt wrote, `Pre` back otherwise; an error gives neither
(etcd may still commit). A client whose callers own nothing of the current state:
`stm_NewSTM_blind` (`Results.lean`). -/
abbrev NewSTM.spec : Prop :=
  ∀ (V : EtcdView GF) (c : Loc) (pfx : GoString) (P : Nat) (apply : GoFunc) (Q : STMSt → Prop) (sl : GoSlice)
    (os : List (STMOpts → STMOpts)) (lo : w64)
    (Pre : IProp GF) (Post : STMSt → w64 → List EtcdKv → List EtcdKv → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ isEtcdSTMClient V c pfx ∗ applySpec V pfx P apply Q ∗ stmOptsAt sl os ∗ etcdReached lo ∗
      ⌜isoValid (stmOptsFold os STMOpts.init).iso ∧
        ∀ k ∈ (stmOptsFold os STMOpts.init).prefetch, pfx <+: k⌝ ∗
      ⌜(stmOptsFold os STMOpts.init).prefetch.length ≤ P ∧ P ≤ stmCallMax ∧
        ∀ k ∈ (stmOptsFold os STMOpts.init).prefetch, k.length ≤ stmKeyMax⌝ ∗
      Pre ∗ stmUpdate V pfx (stmOptsFold os STMOpts.init).iso lo Q Pre Post }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewSTM)) (Val #c)) (Val #apply))
      (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      stmResult pfx (stmOptsFold os STMOpts.init).iso lo Q Pre Post resp err }}

end spec

end concurrency
end EtcdGrove
end Perennial
