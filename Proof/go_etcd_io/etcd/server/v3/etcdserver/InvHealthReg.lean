/-
(pr-nocrash etcd#22675) **The health notifiers' registry** of the server (`server.go`'s
`healthNotifiers`, an `atomic.Pointer[[]HealthNotifier]`): `srvHealthReg s`, the invariant
`AddHealthNotifier` and `GetHealthNotifier` work over (`NewServer` allocates it from the field's zero
value; `srvServeCfg` hands it to `v3rpc.Server`). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- (pr-nocrash etcd#22675) **The health notifiers' registry** `s.healthNotifiers` (an
`atomic.Pointer[[]HealthNotifier]`, `server.go`), in an invariant: nil (as `NewServer` leaves it) or a
pointer to a read-only slice (each `AddHealthNotifier` publishes a fresh one by `CompareAndSwap`). -/
abbrev srvHealthRegAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"healthNotifiers" s

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def srvHealthRegN : Namespace := nroot .@ "etcdserver_health_notifiers"

def srvHealthRegBody (s : Loc) : IProp GF :=
  iprop(∃ p : Loc, typedPointsto (srvHealthRegAddr s)
      ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := p } : sync.atomic.Pointer GoSlice)
      (DFrac.own 1) ∗
    (⌜p = null⌝ ∨ ∃ (sl : GoSlice) (l : List GoInterface), p ↦□ sl ∗ sl ↦*□ l))

instance srvHealthRegBody_timeless (s : Loc) : Timeless (srvHealthRegBody (GF := GF) s) := by
  unfold srvHealthRegBody; infer_instance

def srvHealthReg (s : Loc) : IProp GF := iprop(inv srvHealthRegN (srvHealthRegBody s))

instance srvHealthReg_persistent (s : Loc) : Persistent (srvHealthReg (GF := GF) s) := by
  unfold srvHealthReg; infer_instance

end defs

end EtcdGrove
end Perennial
