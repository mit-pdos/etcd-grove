/- Lean-first (no Rocq counterpart).

I-W. Restart-store transitions at the generic history owner. The store's client half
selects the actual history even while the handle stays open. No ownership transfer
to the caller, and no assumption that a record survived a crash.
-/
module
public import Proof.go_etcd_io.raft.v3.BootFixFacts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpen

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie keepTie_raise bootFixOf_crash)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. While the files are at rest both history shares are available. Move them
and both abstract halves even for a pending drop, retaining the old synced cut. -/
theorem ownerDrop (γs γw : GName) (cl : Cluster) (S : RaftState) (sd : w64 → IProp GF)
    (md : Robust.WalMeta) (H : WalHist) (hnz : walNz H ≠ []) :
    ⊢ walHistShK (GF := GF) γs (1 : Qp).half H -∗ walHistShK γs (1 : Qp).half H -∗
      walAbsU γw (1 : Qp).half (wOfR md H false) -∗ walAbsU γw (1 : Qp).half (wOfR md H false) -∗
      keepTie cl S H H.length -∗ storeCertR cl sd (wOfR md H false) ==∗
      walHistShK γs (1 : Qp).half (walRestartHist H) ∗ walHistShK γs (1 : Qp).half (walRestartHist H) ∗
      walAbsU γw (1 : Qp).half (wOfR md H true) ∗ walAbsU γw (1 : Qp).half (wOfR md H true) ∗
      keepTie cl S (walRestartHist H) H.length ∗ storeCertR cl sd (wOfR md H true) := by
  iintro H1 H2 Hc Hs #Ht #Hcert
  imod walHistShK_update_halves γs H (walRestartHist H)
    (List.prefix_iff_eq_take.2 (Robust.walRestartHist_take H).symm) $$ H1 H2 with ⟨H1, H2⟩
  iunfold walAbsU at Hc Hs
  imod (ghostVar_update_halves (GF := GF) (wOfR md H true) γw _ _) $$ Hc Hs with ⟨Hc, Hs⟩
  imodintro
  iunfold walAbsU
  iframe H1 H2 Hc Hs
  isplitl
  · have e := keepTie_restart (GF := GF) cl S H true
    simp only [↓reduceIte] at e
    iapply e.1; iexact Ht
  · iapply storeCertR_wOfR cl sd md H false true (by decide) hnz; iexact Hcert

/-- I-W. Sync without append before the handoff. The store and code together can
move the abstract count to the exact normalized mark of the same incarnation. -/
theorem ownerSync (E : CoPset) (hE : ↑walHistKN ⊆ E) (h : WalH GF) (γs γw : GName)
    (cl : Cluster) (S : RaftState) (Hs0 H : WalHist) (m m' : Nat)
    (hm : m ≤ m') (hm' : m' ≤ H.length) (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md H m) -∗ keepTie cl S H m -∗
      WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m' ={E}=∗
      walHistShK γs (1 : Qp).half H ∗ walAbsU γw (1 : Qp).half (walAbsOfHist h.md H m') ∗
      keepTie cl S H m' ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m' ∗
      ⌜walRestOkR Hs0 h.md H m' (walAbsOfHist h.md H m')⌝ := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Hsh Hcode #Htie #Hsy
  iunfold walHistInvK at Hinv
  iinv Hinv with Hi Hclose
  all_goals first | exact hE | skip
  icases Hi with (Hb | Ht)
  rotate_left
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Ht with ⟨%Hf, >Ht⟩
    iexfalso; iapply walHistShK_half_full γs H Hf $$ Hsh Ht
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs2, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%c, Hb⟩
  icases Hb with ⟨>Hr, >Hsh2, >Hab⟩
  ihave %Heq := walHistShK_agree γs _ _ H Hs2 $$ Hsh Hsh2
  subst Heq
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hab, -⟩
  iunfold walAbsU at Hcode
  imod (ghostVar_update_halves (GF := GF) (walAbsOfHist h.md H m') γw _ _) $$ Hcode Hab with ⟨Hcode, Hab⟩
  imod Hclose $$ [Hr Hsh2 Hab] with -
  · inext; ileft; iexists H, (walNz (H.take m')).length
    iframe Hr Hsh2
    iunfold walAbsPartK
    isimp only [walAbsOfHist] at Hab
    iframe Hab
    ipureintro; exact (Robust.walNz_prefix (List.take_prefix m' H)).length_le
  imodintro
  iunfold walAbsU
  iframe Hsh Hcode Hsy
  isplitl
  · iapply keepTie_raise hm; iexact Htie
  · ipureintro; exact walRestOkR_sync m' hok hm hm'

/-- I-W, I-R. Crash before registration after any number of raises. Use the
actual surviving read with the vacancy once, allowing it to advance raft. -/
theorem ownerCrash [StorageModel GF] [go_etcd_io.raft.v3.Assumptions] [CrashGS GF]
    (L2 : GooseLocalGS GF) (h : WalH GF) (W' : WalFs.WalGS GF)
    (γs γw : GName) (cl : Cluster) (sd : w64 → IProp GF) (id cid : w64) (S : RaftState)
    (Hs0 H : WalHist) (m : Nat) (E : CoPset) (hE : ↑walHistKN ⊆ E) (hC : ↑srvClusterN ⊆ E)
    (hmd : h.md = walMetaEnc id cid) (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      keepTie cl S H m -∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m -∗ WalFs.walCrashWal h.W W' -∗
      isCluster cl srvClusterN -∗ nodeVacant cl id -∗ raftState cl id S ={E}=∗
      walHistShK γs (1 : Qp).half H ∗ nodeVacant cl id ∗
      ∃ w' σ' S', ⌜Robust.walAbsCrash (walAbsOfHist h.md H m) w' ∧ w'.contents? = some σ'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { h.toWalA with W := W' } w' ∗
        raftState cl id S' ∗ wal.crashImageR cl S' σ' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Hsh #Htie #Hsy Hcs #Hcl Hv HS
  ihave #Hacc := walHistInvK_acc h γs (walAbsPartK γw h.md) cl sd Hs0.length
    (walAbPairOk_part γw h.md) $$ Hinv
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨-, -, #Hacc, -⟩
  imod Hacc $$ %E %H %(iprop(∃ w' σ',
    ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ w'.contents? = some σ'⌝ ∗
    WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { h.toWalA with W := W' } w' ∗
    (wal.crashImageR (GF := GF) cl S σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S σ')))
    %hE Hsh [Hcs] with ⟨Hsh, %w', %σ', %hw, Hrest, Himage⟩
  · iintro Hr
    icases Robust.walHistH_crashK h W' H m id cid hmd $$ [Hcs Hr] with ⟨Hr, %j, %hj, Hf⟩
    · iframe Hcs Hr Hsy
    imodintro
    iframe Hr
    iapply walRestRep_ofPrefixT L2 h.toWalA W' id cid cl S H m j hok.2.2.1 hok.2.1 hj
    iframe Htie Hf
  imod bootFixOf_crash raftBootFixC_law cl id S σ' E hC $$ Hcl Hv HS Himage with ⟨Hv, %S', HS, Himg⟩
  imodintro
  iframe Hsh Hv
  iexists w', σ', S'
  iframe Hrest HS Himg
  ipureintro; rw [hmd]; exact hw

#print axioms ownerDrop
#print axioms ownerSync
#print axioms ownerCrash

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
