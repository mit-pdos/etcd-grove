/-
(hraft_robust R6) **The crash wand's lemmas on raft's dead crash state** (`rg_crash`'s pieces):
* `bundle_deadCore`: the genesis state's dead crash state (a first start's crash after the bootstrap: `mark`);
* `dead_compact`: a compaction (`logWin`'s second disjunct, `DeleteRange(mn, mx)` with the frontier, latest and
  durable bounds of `mx`) that survived keeps the dead crash state valid over the image with the prefix deleted
  (`lo` raised to `mx + 1`), with `raft_crash_auth`'s authorities.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Vacant

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open EtcdGrove

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

variable (γ : GNames) (i : SID)

/-- **The genesis state's dead crash state** (see the file header), at any context. -/
theorem bundle_deadCore (rc : RCtx GF) (sst : StableAbs)
    (hsst : sst.ints.lookup (go!"CurrentTerm" : List w8) = (if i ∈ γ.cv γ.g.data then some (W64 1) else none) ∧
      sst.ints.lookup (go!"LastVoteTerm" : List w8) = none) :
    srvBundle γ i ⊢ isSrv γ i ∗ deadCore γ rc i (freshDur γ.cv γ.g i sst) := by
  iintro Hb
  ihave ⟨#Hs, Hv⟩ := fresh_vacant γ i
    { rc with ownL := fun _ => iprop(True), ownS := fun _ => iprop(True), ownSS := fun _ => iprop(True) } sst hsst
    $$ [Hb]
  · iframe Hb
    isplitl []; · itrivial
    isplitl []; · itrivial
    itrivial
  iframe Hs
  iunfold srvVacant at Hv
  icases Hv with ⟨Ho, Hdv, Hlc, Htc, Hcc, -, -, -, %Hp, -, Htp, Hdp⟩
  obtain ⟨hlo, hlc, hvm, htd, hci, -, -, hrest⟩ := Hp
  unfold deadCore
  iframe Ho Hdv Hlc Htc Hcc Htp Hdp
  isplitl []
  · ipureintro; exact ⟨hlo, hlc, hvm, htd, hci, hrest⟩
  unfold latestDur latestOk freshDur
  dsimp only
  isplitl []; · itrivial
  ileft; ipureintro; rfl

/-- **A surviving compaction** (see the file header). -/
theorem dead_compact (rc : RCtx GF) (X : SrvDur) (mn mx : Nat) (hi' : w64) :
    deadCore γ rc i X ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗
      monoNatAuthOwn rc.dur.lat 1 (latIdxD X.lat) ∗ compLb rc mx ∗ latLb rc mx ⊢
      ∃ X' : SrvDur, deadCore γ rc i X' ∗
        ⌜X'.A = X.A.delete mn mx hi' ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.s = X.s ∧ X'.dp = X.dp ∧ X'.tp = X.tp⌝ := by
  iintro ⟨Hc, Hca, Hla, #Hcl, #Hll⟩
  unfold compLb latLb
  ihave %h1 := monoNatLbOwn_valid _ _ _ _ $$ Hca Hcl
  ihave %h2 := monoNatLbOwn_valid _ _ _ _ $$ Hla Hll
  unfold deadCore
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
  obtain ⟨⟨hlo1, hlo2⟩, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  iexists { X with A := X.A.delete mn mx hi', lo := Max.max X.lo (mx + 1) }
  dsimp only
  iframe Ho Hdv Hlc Htc Hcc Hlat Htp Hdp
  ipureintro
  refine ⟨⟨⟨fun k e hk => ?_, fun k hk1 hk2 => ?_⟩, by omega, hvm, htd, hci,
    ⟨⟨fun d hd => ?_, hpd, by omega⟩, hcd, hq5a, hq5b⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [LogAbs.delete_m, crash_lookup_del] at hk
    split at hk
    · cases hk
    · exact hlo1 k e hk
  · rw [LogAbs.delete_m, crash_lookup_del, if_neg (by omega)]
    exact hlo2 k (by omega) hk2
  · have := hdl d hd; have := hcd d hd; omega

end crash

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
