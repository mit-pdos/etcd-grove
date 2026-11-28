/-
`rserver.readN0`'s spec (hraft_robust R6; `rserver.go`): the marker `dir/n0` read through `durable.Read`, at an
atomic update on the caller's half of its durable state (`DurFs.durSt`, which the caller keeps in its own
invariant, `rgInv`), as `durable.Read.spec`: the marker's size and `true` if the contents are a valid marker
(`n0Of`: one byte, `1..NS`), `0` and `false` otherwise.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.BootDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

variable [GooseExts] [GoGlobalContext] in
/-- What `readN0` returns of the marker's size (`n0Of`): `(n, true)`, or `(0, false)` with no valid marker. -/
def n0Res : Option Nat → val
  | some n => PairV #(W64 (n : Int)) #true
  | none => PairV #(W64 0) #false

end github_com.hashicorp.raft.examples.hraftnet.rserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet.rserver EtcdGrove

/-- `readN0(dir)`, `dir/n0` the durable file `f`: `durable.Read(n0File(dir))`, its update committed on the
caller's `durSt` (kept); returns `n0Res (n0Of s.cur)`. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.rserver.readN0.spec : Prop :=
  ∀ (γ : DurFs.DurGS) (f : DurFs.DFile) (R : Fs.Roots) (qc : Qp) (dir : GoString), f.Ok →
    f.name = dir ++ go!"/n0" →
  ⊢ ∀ Φ : val → IProp GF,
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver -∗
    Fs.osInv (GF := GF) -∗ Fs.osSharedInv (GF := GF) R -∗ DurFs.durInv (GF := GF) γ f -∗
    DurFs.durHandle (GF := GF) γ f R -∗ Fs.osCallPerm (GF := GF) (Fs.callKey R f.d) qc -∗
    (AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) γ s }> @ DurFs.durAuMask, ∅
      <{ DurFs.durSt (GF := GF) γ s, COMM
        (DurFs.durHandle (GF := GF) γ f R -∗ Fs.osCallPerm (GF := GF) (Fs.callKey R f.d) qc -∗
          Φ (n0Res (n0Of s.cur))) }>) -∗
    WP (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.rserver.readN0)) (Val #dir)) {{ Φ }}

end spec

end Perennial
