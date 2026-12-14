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
    (cl : Cluster) (S : RaftState) (Hs0 H Hl : WalHist) (m m' n : Nat)
    (hm : m ≤ m') (hm' : m' ≤ H.length) (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl n) -∗ keepTie cl S H m ={E}=∗
      walHistShK γs (1 : Qp).half H ∗ walAbsU γw (1 : Qp).half (walAbsOfHist h.md H m') ∗
      keepTie cl S H m' ∗
      ⌜walRestOkR Hs0 h.md H m' (walAbsOfHist h.md H m') ∧ Robust.walReadsOf Hl = Robust.walReadsOf H⌝ := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Hsh Hcode #Htie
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
  isimp only [walAbsOfHist] at Hcode
  icombine Hcode Hab gives %Hag
  have hr := (WalAbs.made.inj Hag.2).2.1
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
  iframe Hsh Hcode
  isplitl
  · iapply keepTie_raise hm; iexact Htie
  · ipureintro; exact ⟨walRestOkR_sync m' hok hm hm', hr⟩

/-- I-W. Sync changes the mark, preserving the committed reads and certificates. -/
theorem storeCertR_mark (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta)
    (H : WalHist) (m n : Nat) :
    storeCertR cl sd (walAbsOfHist md H m) ⊢ storeCertR cl sd (walAbsOfHist md H n) := by
  iintro Hc
  iunfold storeCertR at Hc
  icases Hc with ⟨%C, %A, #HC, %hc, #HA⟩
  iunfold storeCertR
  iexists C, A
  iframe HC HA
  ipureintro
  simp only [walAbsOfHist, walOf_made] at hc ⊢
  refine ⟨?_, hc.2⟩
  intro md' H' n' he
  cases he
  rw [List.length_map, Robust.walReadsOf_length]
  exact (Robust.walNz_prefix (List.take_prefix _ H)).length_le

/-- I-W, I-CU. Sync without a write at the restart store. The opening step and
each write give the code a lower bound Hl on the shared history. A later
non-writing suffix cannot be distinguished by abstract agreement, so compare
the actual normalized lengths and retain the larger raw mark. -/
theorem storeR_sync (E : CoPset) (hW : ↑walStoreRN ⊆ E) (hE : ↑walHistKN ⊆ E ∖ ↑walStoreRN)
    (h : WalH GF) (γs γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (Hl : WalHist) (n : Nat) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ storeInvR h.toWalA γw cl nid sd sloc -∗ histGsR γw γs -∗
      walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShLbK γs Hl -∗
      WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hl.length -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ allocPendR γw (1 : Qp).half -∗
      ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) -∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl n) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ allocPendR γw (1 : Qp).half ∗
      ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl Hl.length) := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  iintro #Hinv #Hgs #Hown #Hlb #Hsy Hnc Hpend Hpin Hw
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod (storeBody_elim h.toWalA γw cl nid sd) $$ Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%p, %Hs0, %S, %γsh, %id, %cid, %H, %m, Hb, Hprev, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr, #Hgs', Hct, Hs⟩
  icases ghostVar_agree (WalU.auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst p
  icases histGsR_agree γw _ _ $$ Hgs Hgs' with %he
  subst γsh
  iunfold storeRaftRL at HR
  icases HR with (⟨HS, Hpre⟩ | ⟨-, #Ha, -⟩)
  rotate_left
  · iexfalso; iapply allocPendR_allocatedR γw _ $$ Hpend Ha
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%σ, %dr, %hbad, -⟩ | ⟨%hp, #Hcert⟩)
  · simp at hbad
  have hmd := hp.2 h.γ.inc h.γh h.md rfl
  iunfold storePreR at Hpre
  icases Hpre with ⟨Hp, Hsh, #Ht, #Hcs, %hok⟩
  rw [← hmd] at hok
  ihave %hpre := walHistShK_lb_agree γs _ H Hl $$ Hsh Hlb
  have hm : m ≤ H.length := hok.2.2.2.1
  have hn : max m Hl.length ≤ H.length := Nat.max_le.mpr ⟨hm, hpre.length_le⟩
  ihave Hsy' : ▷ storeOwnerR h.toWalA γw γs ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR)
      (max m Hl.length) $$ [Hprev]
  · rcases Nat.le_total m Hl.length with hle | hle
    · rw [Nat.max_eq_right hle]
      inext; iunfold storeOwnerR; iright; iexists h
      iframe Hown Hsy
      ipureintro; exact ⟨rfl, rfl⟩
    · rw [Nat.max_eq_left hle]; iexact Hprev
  -- When the store is already ahead, its previous bound is under a later.
  -- The open owner update needs only abstract halves and history agreement.
  imod ownerSync (E ∖ ↑walStoreRN) hE h γs γw cl S Hs0 H Hl m (max m Hl.length) n
      (Nat.le_max_left _ _) hn hok $$ Hown Hsh Hw Ht with ⟨Hsh, Hw, #Ht, %hf⟩
  obtain ⟨hok', hreads⟩ := hf
  imod Hclose $$ [Hct Hs Hsh Hp HS Hsy'] with -
  · inext; ileft; iunfold storeCoreR
    iexists ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR), Hs0, S, γs, id, cid, H, (max m Hl.length)
    iframe Hsy'
    isplitl [Hct Hs]
    · iunfold storeCoreTR; iframe Hct Hs Hsr Hgs
      iunfold walRepRS; iright; isplitr
      · ipureintro; exact hp
      iapply storeCertR_mark cl sd (walMetaEnc id cid) H m (max m Hl.length); iexact Hcert
    iunfold storeRaftR; ileft; iframe HS
    iunfold storePreR; iframe Hp Hsh Ht Hcs
    ipureintro; rw [← hmd]; exact hok'
  have hcount : (walNz (H.take (max m Hl.length))).length = (walNz Hl).length := by
    have hle := Robust.walNz_take_mono H (Nat.le_max_right m Hl.length)
    rw [← List.prefix_iff_eq_take.mp hpre] at hle
    have he := congrArg List.length hreads
    rw [Robust.walReadsOf_length, Robust.walReadsOf_length] at he
    exact Nat.le_antisymm (Nat.le_trans (Robust.walNz_prefix (List.take_prefix _ H)).length_le (Nat.le_of_eq he.symm)) hle
  imodintro
  iframe Hnc Hpend Hpin
  isimp only [walAbsOfHist, List.take_length, hreads]
  isimp only [walAbsOfHist, hcount] at Hw
  iexact Hw

#print axioms storeR_sync

/-- I-W, I-R. Crash before registration after any number of raises. Use the
actual surviving read with the vacancy once, allowing it to advance raft. -/
theorem ownerCrash [StorageModel GF] [go_etcd_io.raft.v3.Assumptions] [CrashGS GF]
    (L2 : GooseLocalGS GF) (h : WalH GF) (W' : WalFs.WalGS GF)
    (γs γw : GName) (cl : Cluster) (sd : w64 → IProp GF) (nid id cid : w64) (S : RaftState)
    (Hs0 H : WalHist) (m : Nat) (E : CoPset) (hE : ↑walHistKN ⊆ E) (hC : ↑srvClusterN ⊆ E)
    (hmd : h.md = walMetaEnc id cid) (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      keepTie cl S H m -∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m -∗ WalFs.walCrashWal h.W W' -∗
      isCluster cl srvClusterN -∗ nodeVacant cl nid -∗ raftState cl nid S ={E}=∗
      walHistShK γs (1 : Qp).half H ∗ nodeVacant cl nid ∗
      ∃ w' σ' S', ⌜Robust.walAbsCrash (walAbsOfHist h.md H m) w' ∧ w'.contents? = some σ'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { h.toWalA with W := W' } w' ∗
        raftState cl nid S' ∗ wal.crashImageR cl S' σ' := by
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
  imod bootFixOf_crash raftBootFixC_law cl nid S σ' E hC $$ Hcl Hv HS Himage with ⟨Hv, %S', HS, Himg⟩
  imodintro
  iframe Hsh Hv
  iexists w', σ', S'
  iframe Hrest HS Himg
  ipureintro; rw [hmd]; exact hw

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

/-- I-W, I-R. Spend the restart store's crash token once and return the area
token before asking for the crashed files. Before allocation, either phase
recovers from its actual cut. After allocation the receipt selects raft's
durability handler, which owns the client history half. -/
theorem storeR_crash [StorageModel GF] [go_etcd_io.raft.v3.Assumptions] [CrashGS GF]
    (L2 : GooseLocalGS GF) (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) (E : CoPset) (hW : ↑walStoreRN ⊆ E) (hE : ↑walHistKN ⊆ E)
    (hC : ↑srvClusterN ⊆ E) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W;
    ⊢ storeInvR a γw cl nid sd sloc -∗ token (GF := GF) (WalU.auxOf γw).1 -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) -∗ £ 1 ={E}=∗
      WalFs.walCrashTok ∗ (□ allocatedR γw ∗
          (∃ Hs0 : WalHist, histAtR γw Hs0 ∗ storeDurR a γw cl nid sd cl.bootLen (storeAnchorR Hs0 nid sloc)) ∨
        ∃ (Hs0 H : WalHist) (md : Robust.WalMeta) (m : Nat),
          ⌜walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ ∗
          bootPendingR γw cl nid Hs0 md ∗ storeCertR cl sd (walAbsOfHist md H m) ∗
          ∀ W' : WalFs.WalGS GF, WalFs.walCrashWal a.W W' -∗
            isCluster cl srvClusterN -∗ nodeVacant cl nid ={E}=∗
            nodeVacant cl nid ∗ ∃ w' σ' S',
              ⌜Robust.walAbsCrash (walAbsOfHist md H m) w' ∧ w'.contents? = some σ'⌝ ∗
              WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' ∗
              raftState cl nid S' ∗ wal.crashImageR cl S' σ') := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hinv Htk #Hcr Hlc
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with (Hb | ⟨-, Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  imod Hclose $$ [Htk] with -
  · inext; iright; iframe Hcr Htk
  iunfold storeCoreR at Hb
  icases Hb with ⟨%p, %Hs0, %S, %γs, %id, %cid, %H, %m, Hb, #Hown, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr, -, Hct, -⟩
  iunfold storeCtR at Hct
  icases Hct with ⟨Hct, -⟩
  imodintro
  iframe Hct
  iunfold storeRaftR at HR
  icases HR with (⟨HS, Hpre⟩ | ⟨-, #Ha, Hd⟩)
  rotate_left
  · ileft; iframe Ha
    iexists Hs0; iframe Hd
    iapply histSR_histAtR γw Hs0 S $$ Hsr
  iunfold storePreR at Hpre
  icases Hpre with ⟨Hp, Hsh, #Ht, -, %hok⟩
  iright
  iexists Hs0, H, (walMetaEnc id cid), m
  isplitr
  · ipureintro; exact hok
  iframe Hp
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%σ, %dr, %hp, HK, -, -, #Hcert⟩ | ⟨%hp, #Hcert⟩)
  all_goals
    iframe Hcert
    iintro %W' Hcs #Hcl Hv
  · obtain ⟨-, rfl, rfl, -⟩ := hp
    icases walFilesK_crashP a W' id cid p.1 σ Hs0 dr $$ [Hcs HK] with ⟨%j, %hj, Hf⟩
    · iframe Hcs HK
    icases walRestRep_ofPrefixT L2 a W' id cid cl S _ Hs0.length j hok.2.2.1 hok.2.1 hj $$
      [Hf] with ⟨%w', %σ', %hw, Hrest, Himg⟩
    · iframe Ht Hf
    imod bootFixOf_crash raftBootFixC_law cl nid S σ' E hC $$ Hcl Hv HS Himg with ⟨Hv, %S', HS, Himg⟩
    imodintro
    iframe Hv
    iexists w', σ', S'
    iframe Hrest HS Himg
    ipureintro; exact hw
  · iunfold storeOwnerR at Hown
    icases Hown with (%hno | ⟨%h, %he, #Hsy, #Hinv⟩)
    · exact absurd hno hp.1
    obtain ⟨rfl, rfl⟩ := he
    have hmd := hp.2 h.γ.inc h.γh h.md rfl
    rw [← hmd] at hok
    imod ownerCrash L2 h W' γs γw cl sd nid id cid S Hs0 H m E hE hC hmd hok $$
      Hinv Hsh Ht Hsy Hcs Hcl Hv HS with ⟨-, Hv, %w', %σ', %S', %hw, Hrest, HS, Himg⟩
    imodintro
    iframe Hv
    iexists w', σ', S'
    iframe Hrest HS Himg
    ipureintro; rw [← hmd]; exact hw

#print axioms storeR_crash

#print axioms ownerDrop
#print axioms ownerInstall
#print axioms ownerAppend
#print axioms ownerRaised
#print axioms ownerSync
#print axioms ownerCrash

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
