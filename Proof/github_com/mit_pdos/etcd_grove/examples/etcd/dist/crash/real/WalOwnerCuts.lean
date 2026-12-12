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

/-- I-W. The handle step moves the at-rest halves into the owner. A drop can
extend the history, but the abstract count still uses the prefix at the old end. -/
theorem ownerInstall (E : CoPset) (h : WalH GF) (γs γw : GName) (Hs0 : WalHist) :
    ⊢ walHistH h (walRestartHist Hs0) true -∗
      walHistShK γs (1 : Qp).half (walRestartHist Hs0) -∗
      walAbsU γw (1 : Qp).half (wOfR h.md Hs0 true) ={E}=∗
      walHistInvK h γs (walAbsPartK γw h.md) := by
  iintro Hr Hsh Hab
  iunfold walAbsU at Hab
  isimp only [wOfR, ↓reduceIte, walAbsOfHist, Robust.walRestartHist_take] at Hab
  iapply walHistInvK_alloc E h γs (walAbsPartK γw h.md) (walRestartHist Hs0)
    (walNz Hs0).length $$ Hr Hsh
  iunfold walAbsPartK
  iframe Hab
  ipureintro
  exact (Robust.walNz_prefix (List.prefix_iff_eq_take.2 (Robust.walRestartHist_take Hs0).symm)).length_le

/-- I-W, I-CU. The simultaneous update inside a pre-handoff write. Even if the
write does not add a record, both history halves follow the operation, and both
abstract halves retain the exact old normalized count. The companion's count is
read from the owner, so agreement with the code's mark must be proved. -/
theorem ownerAppend (γs γw : GName) (md : Robust.WalMeta) (H : WalHist) (m c : Nat)
    (o : WalOp) (hm : m ≤ H.length) :
    ⊢ walHistShK (GF := GF) γs (1 : Qp).half H -∗ walHistShK γs (1 : Qp).half H -∗
      walAbsPartK γw md H c -∗ walAbsU γw (1 : Qp).half (walAbsOfHist md H m) ==∗
      walHistShK γs (1 : Qp).half (H ++ [o]) ∗ walHistShK γs (1 : Qp).half (H ++ [o]) ∗
      walAbsPartK γw md (H ++ [o]) c ∗ walAbsU γw (1 : Qp).half (walAbsOfHist md (H ++ [o]) m) ∗
      ⌜c = (walNz (H.take m)).length⌝ := by
  iintro H1 H2 Ha Hc
  imod walHistShK_update_halves γs H (H ++ [o]) (List.prefix_append _ _) $$ H1 H2 with ⟨H1, H2⟩
  iunfold walAbsPartK at Ha
  iunfold walAbsU at Hc
  icases Ha with ⟨Ha, %hb⟩
  isimp only [walAbsOfHist] at Hc
  icombine Ha Hc gives %Hag
  have hc : c = (walNz (H.take m)).length := (WalAbs.made.inj Hag.2).2.2
  imod (ghostVar_update_halves (WalAbs.made md (Robust.walReadsOf (H ++ [o])) c) γw _ _) $$
    Ha Hc with ⟨Ha, Hc⟩
  imodintro
  iframe H1 H2
  iunfold walAbsU
  isimp only [walAbsOfHist, List.take_append_of_le_length hm, ← hc]
  iframe Hc
  iunfold walAbsPartK
  iframe Ha
  ipureintro
  exact Nat.le_trans hb (Robust.walNz_prefix (List.prefix_append H [o])).length_le

/-- I-CU, I-W. Rebuild the pre-handoff crash facts for a commit raise without
assuming that the raised hard state is durable. Every older surviving prefix
keeps its own image. The new endpoint uses the boot correction. -/
theorem ownerRaised (cl : Cluster) (S : RaftState) (md : Robust.WalMeta)
    (Hs0 H : WalHist) (m : Nat) (st : HardStateM) (σ : StorContents)
    (hok : walRestOkR Hs0 md H m (walAbsOfHist md H m)) (hr : walRead H = some σ)
    (hm : uint.nat (walLastHS H).Commit' < uint.nat st.Commit')
    (hlive : ∀ m' al', WalOpG.snap m' al' ∈ walLive H → uint.nat m'.Index' ≤ uint.nat (walLastHS H).Commit')
    (hcl : walCommitLe (H ++ [.save st []])) (hmo : walCommitMono (H ++ [.save st []])) :
    keepTie (GF := GF) cl S H m ∗ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S { σ with hs := st } ⊢
      keepTie cl S (H ++ [.save st []]) m ∗
      ⌜walRestOkR Hs0 md (H ++ [.save st []]) m (walAbsOfHist md (H ++ [.save st []]) m)⌝ := by
  have he := hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at he
  iintro HH
  isplitl [HH]
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.keepTie_save_raise st σ hr hm hlive; iexact HH
  · ipureintro
    exact walRestOkR_snoc _ hok (by rw [walRead_snoc_save_raise H st σ hr hm hlive]; rfl) hcl hmo
      (walIdxLe_append he.2.2.2.1 (walIdxLe_save (by simp))) (SnapPos_snoc_save st [] he.2.2.2.2)

#print axioms ownerDrop
#print axioms ownerInstall
#print axioms ownerAppend
#print axioms ownerRaised
#print axioms ownerSync
#print axioms ownerCrash

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
