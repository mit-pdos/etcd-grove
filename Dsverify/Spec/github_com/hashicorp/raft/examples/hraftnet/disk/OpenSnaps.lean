/-
(hraft_robust R3) The spec of `disk.OpenSnaps` (`snap.go`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SinkDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section sec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]
variable [dur_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]

open github_com.hashicorp.raft proto github_com.hashicorp.raft.examples.hraftnet.disk EtcdGrove

/-- `OpenSnaps(dir)` on a file holding `v`, an image's encoding, whose `durable` state `⟨v, none⟩` the caller keeps
(in its own invariant) until the boot: through two atomic updates on it, the read's (the state unchanged; the
caller shows `v` is a well-formed image's encoding; its commit gives the second) and the boot's, which takes the
state into a fresh generation `g`'s invariant (idle, the caller's `Qc`, `Wf`) and gives the caller `g`, its crash
token, the client view at `lat'` and the image `v` decodes to, whose latest `lat'` matches (`latMatch`) with its
servers `svs'` (`latSrvs`, in this generation's memory). So a crash before the boot finds the state with the
caller, and one after it finds `g`. (`OpenSnaps`'s error returns, `ErrMissing` and `decode`'s, are excluded by the
read's `v`.) -/
abbrev github_com.hashicorp.raft.examples.hraftnet.disk.OpenSnaps.spec : Prop :=
  ∀ (γd : DurFs.DurGS) (f : DurFs.DFile) (R : Fs.Roots) (qc : Qp) (dir : GoString)
    (Qc : SnapshotMeta → List w8 → IProp GF) (Wf : IProp GF) (v : Option GoString),
  f.Ok → f.name = dir ++ go!"/snap" →
  ⊢ ∀ Φ : val → IProp GF,
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk -∗
    Fs.osInv -∗ Fs.osSharedInv R -∗ DurFs.durInv γd f -∗
    DurFs.durHandle γd f R -∗ Fs.osCallPerm (Fs.callKey R f.d) qc -∗
    (AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) γd s ∗
        ⌜s = ⟨v, none⟩ ∧ ∃ S : SnapImg, S.Ok ∧ v = some (encSnap S)⌝ }> @ DurFs.durAuMask, ∅
      <{ DurFs.durSt (GF := GF) γd s, COMM
        AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) γd s ∗ ⌜s = ⟨v, none⟩⌝ }> @ ⊤, ∅
          <{ ∀∀ (g : SnapGen) (lat' : SnapLatest), ⌜g.γd = γd ∧ g.f = f ∧ g.R = R⌝ ∗ snapsInv g Qc Wf ∗
              token g.γk ∗ snapsOwn g lat' ∗
              ∃ (S : SnapImg) (svs' : List Server), ⌜S.Ok ∧ v = some (encSnap S) ∧ latMatch lat' S.latest svs'⌝ ∗
                latSrvs lat' svs',
            COMM (∀ s : Loc, isSnaps g s Qc Wf -∗ Φ (PairV #s #interface.nil)) }> }>) -∗
    WP (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.disk.OpenSnaps)) (Val #dir)) {{ Φ }}

end sec

end Perennial
