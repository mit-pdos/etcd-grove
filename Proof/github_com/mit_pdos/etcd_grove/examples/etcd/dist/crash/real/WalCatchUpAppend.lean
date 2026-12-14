/- I-CU, I-W. A pre-handoff write through the pinned restart store. The
history owner and the restart store both open at the physical update's
mask. A retry restores all of the caller's linear resources. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz walReadsOf)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie bootFixOf)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-CU, I-W. Open the two invariants in order. Agreement on physical
history shares names the exact old history. Agreement on abstract halves
fixes the normalized count, even if the physical mark differs. The caller's
prefix and the actual history can differ only by nonwriting operations. -/
theorem storeR_appendAU (h : WalH GF) (γs γw : GName) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (S : RaftState) (Hs0 Hl : WalHist)
    (n : Nat) (o : WalOp) (Q : WalHist → IProp GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ storeInvR h.toWalA γw cl nid sd sloc -∗ histGsR γw γs -∗ histSR γw Hs0 S -∗
      walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShLbK γs Hl -∗
      allocPendR γw (1 : Qp).half -∗
      ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) -∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl n) -∗
      □ walOpCert cl sd o -∗
      (∀ (H : WalHist) (m : Nat),
        ⌜Hl <+: H ∧ walNz Hl = walNz H ∧ walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)⌝ -∗
        keepTie cl S H m -∗ storeCertR cl sd (walAbsOfHist h.md H m) -∗
        keepTie cl S (H ++ [o]) m ∗ storeCertR cl sd (walAbsOfHist h.md (H ++ [o]) m) ∗
        ⌜walRestOkR Hs0 h.md (H ++ [o]) m (walAbsOfHist h.md (H ++ [o]) m)⌝ ∗ Q H) -∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ H : WalHist, walHistH h H true }> @ WalFs.walAuMask, ∅
          <{ walHistH h (H ++ [o]) true,
            COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
              allocPendR γw (1 : Qp).half ∗
              ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
              walAbsU γw (1 : Qp).half (WalAbs.made h.md (walReadsOf (H ++ [o])) (walNz (Hl.take n)).length) ∗
              walHistShLbK γs (H ++ [o]) ∗ walHistLb h (H ++ [o]) ∗ Q H }>) := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  have hE : (↑walHistKN : CoPset) ⊆ WalFs.walAuMask ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨walHistKN_sub_walAuMask p hp, fun hw => hd p ⟨hp, hw⟩⟩
  iintro #Hinv #Hgs #Hstate #Hown #Hlb Hpend Hpin Hw #Hoc Hstep Hnc
  iauintro
  unfold atomic_acc
  iunfold storeInvR at Hinv
  imod inv_acc walStoreRN_sub_walAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod (storeBody_elim h.toWalA γw cl nid sd) $$ Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%p, %Hs1, %S1, %γsh, %id, %cid, %H, %m, Hb, Hprev, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr, #Hgs', Hct, Hs⟩
  ihave %he := histSR_agree γw _ _ _ _ $$ Hstate Hsr
  obtain ⟨rfl, rfl⟩ := he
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
  iunfold walHistInvK at Hown
  iinv Hown with Hi Hback
  all_goals first | exact hE | skip
  icases Hi with (Hb | Htaken)
  rotate_left
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Htaken with ⟨%Hf, >Hfull⟩
    iexfalso; iapply walHistShK_half_full γs H Hf $$ Hsh Hfull
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%H2, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%c, Hb⟩
  icases Hb with ⟨>Hr, >Hsh2, >Hab⟩
  ihave %Heq := walHistShK_agree γs _ _ H H2 $$ Hsh Hsh2
  subst Heq
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmask
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists H
  iframe Hr
  isplit
  · iintro Hr
    imod Hmask with -
    imod Hback $$ [Hr Hsh2 Hab] with -
    · inext; ileft; iexists H, c; iframe Hr Hsh2 Hab
    imod Hclose $$ [Hct Hs Hsh Hp HS Hprev] with -
    · iapply storeBody_intro h.toWalA γw cl nid sd
        ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) Hs0 S γs id cid H m
      iframe Hprev
      isplitl [Hct Hs]
      · iunfold storeCoreTR; iframe Hct Hs Hsr Hgs
        iunfold walRepRS; iright; iframe Hcert; ipureintro; exact hp
      iunfold storeRaftRL; ileft; iframe HS
      iunfold storePreR; iframe Hp Hsh Ht Hcs
      ipureintro; rw [← hmd]; exact hok
    imodintro
    iframe Hnc Hpend Hpin Hw Hstep
  · iintro Hr
    imod Hmask with -
    iunfold walAbsU at Hw
    iunfold walAbsPartK at Hab
    icases Hab with ⟨Hab, %hc⟩
    isimp only [walAbsOfHist] at Hw
    icombine Hw Hab gives %Hag
    obtain ⟨-, hreads, hcount⟩ := WalAbs.made.inj Hag.2
    have hlen := congrArg List.length hreads
    rw [Robust.walReadsOf_length, Robust.walReadsOf_length] at hlen
    have hnz := List.IsPrefix.eq_of_length (Robust.walNz_prefix hpre) hlen
    isimp only [← hmd] at Hcert
    icases Hstep $$ %H %m [] Ht Hcert with ⟨#Ht', #Hcert', %hok', HQ⟩
    · ipureintro; exact ⟨hpre, hnz, hok⟩
    imod walHistShK_update_halves γs H (H ++ [o]) (List.prefix_append _ _) $$ Hsh Hsh2 with ⟨Hsh, Hsh2⟩
    imod ghostVar_update_halves (WalAbs.made h.md (walReadsOf (H ++ [o])) c) γw _ _
      $$ Hw Hab with ⟨Hw, Hab⟩
    icases walHistShK_lb γs _ _ $$ Hsh with ⟨Hsh, #Hnew⟩
    icases walHistH_lb h (H ++ [o]) true $$ Hr with ⟨Hr, #Hraw⟩
    imod Hback $$ [Hr Hsh2 Hab] with -
    · inext; ileft; iexists (H ++ [o]), c; iframe Hr Hsh2
      iunfold walAbsPartK; iframe Hab
      ipureintro; exact Nat.le_trans hc (Robust.walNz_prefix (List.prefix_append H [o])).length_le
    imod Hclose $$ [Hct Hs Hsh Hp HS Hprev] with -
    · iapply storeBody_intro h.toWalA γw cl nid sd
        ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) Hs0 S γs id cid (H ++ [o]) m
      iframe Hprev
      ihave Hct := storeCtR_handed h.toWalA γw ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR)
        ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) Hs0 H (H ++ [o]) (by simp) $$ Hct
      isplitl [Hct Hs]
      · iunfold storeCoreTR; iframe Hct Hs Hsr Hgs
        iunfold walRepRS; iright; isplitr
        · ipureintro; exact hp
        rw [← hmd]; iexact Hcert'
      iunfold storeRaftRL; ileft; iframe HS
      iunfold storePreR; iframe Hp Hsh Ht'
      isplitr
      · iapply storeCertsR_snoc cl sd Hs0 H o hok.2.2.2.2.1.length_le
        iframe Hcs Hoc
      ipureintro; rw [← hmd]; exact hok'
    imodintro
    iframe Hnc Hpend Hpin Hnew Hraw HQ
    iunfold walAbsU
    rw [hcount]
    iexact Hw


/-- I-CU. A caller can retain a prefix over an unobservable suffix. The
absence of a pending snapshot and the successful read transfer to the
actual history by discarding nonwriting operations. -/
theorem c12_read_eq {Hl H : WalHist} {σ : StorContents} (hnz : walNz Hl = walNz H)
    (hr : walRead Hl = some σ) (hd : walNoDangling Hl) :
    walRead H = some σ ∧ walNoDangling H ∧ walLastHS H = σ.hs := by
  have he : walRead H = some σ := by
    rw [← Robust.walRead_walNz, ← hnz, Robust.walRead_walNz, hr]
  refine ⟨he, ?_, (walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact he)).symm⟩
  intro md al hmd
  have hmem : WalOpG.snap md al ∈ walNz (walLive H) := List.mem_filter.2 ⟨hmd, rfl⟩
  rw [← Robust.walLive_walNz, ← hnz, Robust.walLive_walNz] at hmem
  rw [← Robust.walLastHS_walNz, ← hnz, Robust.walLastHS_walNz]
  exact hd md al (List.mem_filter.1 hmem).1

/-- I-CU. The keepTie part of the raise callback for storeR_appendAU. The boot image justifies
the new end's commit bound. The old prefixes stay at their existing mark. -/
theorem c12_raise (cl : Cluster) (S : RaftState) (md : Robust.WalMeta) (Hs0 Hl : WalHist)
    (σ : StorContents) (st : HardStateM) (hr : walRead Hl = some σ) (hd : walNoDangling Hl)
    (hrise : σ.commit < uint.nat st.Commit') :
    bootFixOf (GF := GF) cl S { σ with hs := st } ⊢
    ∀ (H : WalHist) (m : Nat),
      ⌜Hl <+: H ∧ walNz Hl = walNz H ∧ walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ -∗
      keepTie cl S H m -∗ keepTie cl S (H ++ [.save st []]) m ∗
      ⌜walRestOkR Hs0 md (H ++ [.save st []]) m (walAbsOfHist md (H ++ [.save st []]) m)⌝ ∗
      ⌜walRead (H ++ [.save st []]) = some { σ with hs := st } ∧ walNoDangling (H ++ [.save st []]) ∧
        walReadsOf (H ++ [.save st []]) = walReadsOf Hl ++ [{ σ with hs := st }]⌝ := by
  iintro #Hbf %H %m %hf Ht
  obtain ⟨-, hnz, hok⟩ := hf
  obtain ⟨hread, hnd, hhs⟩ := c12_read_eq hnz hr hd
  have hm : uint.nat (walLastHS H).Commit' < uint.nat st.Commit' := by rw [hhs]; exact hrise
  have hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0) := by
    rintro ⟨-, -, he⟩; rw [he] at hm; simp at hm
  have hn : phsNext (walLastHS H) st = st := by unfold phsNext; exact ite_eq_right hne
  have hlast : walLastHS (H ++ [.save st []]) = st := by rw [walLastHS_snoc_saveP, hn]
  have hi := hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hi
  have hnew := walRead_snoc_save_raise H st σ hread hm hnd
  ihave %hbound : ⌜({ σ with hs := st } : StorContents).commit ≤ ({ σ with hs := st } : StorContents).last⌝ $$ []
  · iunfold bootFixOf at Hbf
    icases Hbf with ⟨%l, %ci, %e, %rt, %cc, -, -, -, Himage⟩
    iunfold wal.crashImageR at Himage
    icases Himage with ⟨%hf, -⟩
    ipureintro; exact hf.2.2.2.2.1
  have hcl : walCommitLe (H ++ [.save st []]) := by
    rw [walCommitLe_eq_at, hlast]
    apply walCommitLeAt_snoc_save (histReads_of_noDangling hread hi.2.1 hnd _ (Nat.le_of_lt hm)).2 _ hbound
    change walReadAt (H ++ [.save st []]) (uint.nat (walLastHS (H ++ [.save st []])).Commit') = _ at hnew
    rwa [hlast] at hnew
  have hmo : walCommitMono (H ++ [.save st []]) :=
    walCommitMono_snoc_save hi.2.2.1 (by rw [hn]; exact (Nat.le_of_lt hm))
  icases ownerRaised cl S md Hs0 H m st σ hok hread hm hnd hcl hmo $$ [Ht] with ⟨Ht', %hok'⟩
  · iframe Ht Hbf
  iframe Ht'
  ipureintro
  refine ⟨hok', hnew, ?_, ?_⟩
  · intro sm al hmem
    rw [walLive_snoc_save] at hmem
    rw [hlast]
    exact Nat.le_trans (hnd sm al (by simpa using hmem)) (Nat.le_of_lt hm)
  · have hw : Robust.walWrites (.save st []) = true := by
      simp [Robust.walWrites]
      exact Or.inr (Or.inr (fun hzero => by rw [hzero] at hm; simp at hm))
    rw [Robust.walReadsOf_snoc_writes H hw, hnew]
    unfold walReadsOf
    rw [hnz]; rfl

/-- I-CU. Record a snapshot above the old commit. The read remains unchanged
until the deciding Save. The precondition bounds this index at the WAL's
limit even before that Save. -/
theorem c12_snap (cl : Cluster) (S : RaftState) (md : Robust.WalMeta) (Hs0 Hl : WalHist)
    (σ : StorContents) (sm : SnapshotMetadataM) (al : Bool)
    (hr : walRead Hl = some σ) (hd : walNoDangling Hl)
    (hrise : σ.commit < uint.nat sm.Index') (hroom : uint.nat sm.Index' ≤ 2 ^ 61 - 1) :
    ⊢ ∀ (H : WalHist) (m : Nat),
      ⌜Hl <+: H ∧ walNz Hl = walNz H ∧ walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ -∗
      keepTie (GF := GF) cl S H m -∗ keepTie cl S (H ++ [.snap sm al]) m ∗
      ⌜walRestOkR Hs0 md (H ++ [.snap sm al]) m (walAbsOfHist md (H ++ [.snap sm al]) m)⌝ ∗
      ⌜walRead H = some σ ∧ walNoDangling H ∧ walReadsOf (H ++ [.snap sm al]) = walReadsOf Hl ++ [σ]⌝ := by
  iintro %H %m %hf Ht
  obtain ⟨-, hnz, hok⟩ := hf
  obtain ⟨hread, hnd, hhs⟩ := c12_read_eq hnz hr hd
  have hm : uint.nat (walLastHS H).Commit' < uint.nat sm.Index' := by rw [hhs]; exact hrise
  have hi := hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hi
  have hnew := (walRead_snoc_snap_above H sm al hm).trans hread
  isplitl [Ht]
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.keepTie_snap_above sm al hok.2.2.2.1 hm; iexact Ht
  ipureintro
  refine ⟨walRestOkR_snoc _ hok (by rw [hnew]; rfl)
    (walCommitLe_snoc_snap sm al hi.2.1 hread) (walCommitMono_snoc_snap sm al hi.2.2.1)
    (walIdxLe_append hi.2.2.2.1 (walIdxLe_snap hroom))
    (SnapPos_snoc_snap sm al (by omega) hi.2.2.2.2), hread, hnd, ?_⟩
  rw [Robust.walReadsOf_snoc_writes H (o := .snap sm al) rfl, hnew]
  unfold walReadsOf
  rw [hnz]; rfl

#print axioms storeR_appendAU
#print axioms c12_raise
#print axioms c12_snap
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
