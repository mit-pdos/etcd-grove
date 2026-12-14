/- Lean-first (no Rocq counterpart).

# The crash-aware durability invariant's laws, proved (etcd-dist D6, task T2, 2026-11-24)

Proofs of `InvWalCrash.lean`'s statements: `rnDurK_crash_law_holds` (the crash), with the pure lemma
it needs (`walRead_snapSrc`: the snapshot of what a restart reads is one of the history's records, or
the records start at index `0`), and `walHistCerts_snapCert`/`walHistCertsK_snapCert` (hence the image's
certificate).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashNz
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplaySeed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The records' snapshot comes from the history `A`**: they start at index `0`, or their
snapshot is (the metadata of) a snapshot record of `A` at their base. -/
def SnapSrc (A : WalHist) (σ : StorContents) : Prop :=
  (σ.b = 0 ∧ σ.snap = none) ∨ ∃ m al, WalOpG.snap m al ∈ A ∧ σ.snap = some (SnapshotM.mk [] m) ∧ uint.nat m.Index' = σ.b

theorem walFold_snapSrc (A : WalHist) :
    ∀ (H : WalHist) (τ σ : StorContents) {d : Bool}, (∀ o ∈ H, o ∈ A) → SnapSrc A τ →
      walFoldChkFrom τ H d = some σ → SnapSrc A σ := by
  intro H
  induction H with
  | nil => intro τ σ d _ hτ h; simp only [walFoldChkFrom, Option.some.injEq] at h; subst h; exact hτ
  | cons o H ih =>
    intro τ σ d hA hτ h
    have hA' : ∀ o' ∈ H, o' ∈ A := fun o' ho' => hA o' (List.mem_cons_of_mem _ ho')
    cases o with
    | snap m al =>
      simp only [walFoldChkFrom] at h
      refine ih _ _ hA' ?_ h
      unfold walSaveSnap
      split
      · exact hτ
      · right
        exact ⟨m, al, hA _ List.mem_cons_self, rfl, rfl⟩
    | save hs es =>
      simp only [walFoldChkFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ents, -, h⟩ := h
      refine ih _ _ hA' ?_ h
      exact hτ
    | drop hd =>
      simp only [walFoldChkFrom] at h
      exact ih _ _ hA' hτ h

/-- **What a restart reads has a snapshot from the history read** (`SnapSrc`). -/
theorem walRead_snapSrc {I : WalHist} {σ : StorContents} (h : walRead I = some σ) : SnapSrc I σ := by
  unfold walRead at h
  refine walFold_snapSrc I _ walFresh σ (fun o ho => walLive_mem (List.mem_filter.1 ho).1) (Or.inl ⟨rfl, rfl⟩) h

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A record set whose snapshot comes from a certified history is certified.** -/
theorem walHistCerts_snapCert (cl : Cluster) (sd : w64 → IProp GF) (Hs I : WalHist) (σ : StorContents)
    (hI : ∀ o ∈ I, o ∈ Hs) (hs : SnapSrc I σ) :
    walHistCerts (GF := GF) cl sd Hs ⊢ walSnapCert cl σ ∗ walSnapDur sd σ := by
  iintro #Hc
  iunfold walSnapCert
  iunfold walSnapDur
  rcases hs with ⟨hb, hn⟩ | ⟨m, al, hm, hsn, hidx⟩
  · isplitl
    · ileft; ipureintro; exact hb
    · ileft; ipureintro; exact hn
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hI _ hm)
    iunfold walHistCerts at Hc
    ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hi $$ Hc
    iunfold walOpCert at Hv
    icases Hv with ⟨#Hv, #Hd⟩
    isplitl
    · iright
      iexists m
      iframe Hv
      ipureintro
      exact ⟨hsn, hidx⟩
    · iright
      iexists m
      iframe Hd
      ipureintro
      exact hsn

/-- (P5-RESTART, option (B), 2026-11-26) **A record set whose snapshot comes from a certified base or
from certified records is certified.** -/
theorem snapFrom_snapCert (cl : Cluster) (sd : w64 → IProp GF) (σ0 τ : StorContents) (X : WalHist)
    (hs : SnapFrom σ0 X τ) :
    walSnapCert (GF := GF) cl σ0 ∗ walSnapDur sd σ0 ∗ walHistCerts cl sd X ⊢
      walSnapCert cl τ ∗ walSnapDur sd τ := by
  iintro ⟨#Hc0, #Hd0, #Hc⟩
  rcases hs with ⟨hb, hsn⟩ | ⟨m, al, hm, hsn, hidx⟩
  · iunfold walSnapCert
    iunfold walSnapCert at Hc0
    iunfold walSnapDur
    iunfold walSnapDur at Hd0
    rw [hb, hsn]
    iframe Hc0 Hd0
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    iunfold walHistCerts at Hc
    ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hi $$ Hc
    iunfold walOpCert at Hv
    icases Hv with ⟨#Hv, #Hd⟩
    iunfold walSnapCert
    iunfold walSnapDur
    isplitl
    · iright
      iexists m
      iframe Hv
      ipureintro
      exact ⟨hsn, hidx⟩
    · iright
      iexists m
      iframe Hd
      ipureintro
      exact hsn

/-- (P5-RESTART, option (B), 2026-11-26) **The body's certificates give each crash prefix's**: the read of
a prefix from the synced lower bound on is certified (`certBaseK_read`, `snapFrom_snapCert`). -/
theorem walHistCertsK_snapCert (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n j : Nat)
    (τ : StorContents) (hnj : n ≤ j) (hj : j ≤ Hs.length) (hrd : walRead (Hs.take j) = some τ) :
    walHistCertsK (GF := GF) cl sl sd Hs n ⊢ walSnapCert cl τ ∗ walSnapDur sd τ := by
  iintro #Hk
  iunfold walHistCertsK at Hk
  icases Hk with ⟨%σ0, %k, %Hb, #Hc0, #Hd0, #Hc, -⟩
  obtain ⟨hkn, hb⟩ := Hb
  iapply snapFrom_snapCert cl sd σ0 τ (Hs.drop k) (certBaseK_read hb (by omega) hj hrd)
  iframe Hc0 Hd0 Hc

/-- **The certificates of a history give those of each of its prefixes.** -/
theorem walHistCerts_take (cl : Cluster) (sd : w64 → IProp GF) (Hs : WalHist) (j : Nat) :
    walHistCerts (GF := GF) cl sd Hs ⊢ walHistCerts cl sd (Hs.take j) := by
  have hs : walHistCerts (GF := GF) cl sd Hs = walHistCerts cl sd (Hs.take j ++ Hs.drop j) := by
    rw [List.take_append_drop]
  rw [hs]
  iintro #Hc
  iunfold walHistCerts at Hc
  ihave ⟨#Hc1, -⟩ := BigSepL.bigSepL_append.1 $$ Hc
  iunfold walHistCerts
  iexact Hc1

/-- I-W. Extending a WAL cannot revive a dropped snapshot in the
prefix. A snapshot live in the result either was live in that prefix
or belongs to the suffix. -/
theorem walLive_snap_append_cases {A B : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (h : WalOpG.snap m al ∈ walLive (A ++ B)) :
    WalOpG.snap m al ∈ walLive A ∨ WalOpG.snap m al ∈ B := by
  obtain ⟨i, hi, hd⟩ := walLive_getElem?_of_mem h
  by_cases hlt : i < A.length
  · left
    rw [List.getElem?_append_left hlt] at hi
    rw [List.drop_append_of_le_length (by omega)] at hd
    unfold walDropsAfter at hd
    rw [List.any_append, Bool.or_eq_false_iff] at hd
    exact walLive_mem_of_getElem? hi hd.1
  · right
    rw [List.getElem?_append_right (by omega)] at hi
    exact List.mem_iff_getElem?.2 ⟨_, hi⟩

/-- I-W. A restart at a history with no dangling live records needs
no certificate for snapshots that have already been dropped. -/
theorem walDanglingValid_of_noDangling (cl : Cluster) (sl : Option GName) (H : WalHist)
    (h : walNoDangling H) : ⊢ walDanglingValid (GF := GF) cl sl H := by
  iunfold walDanglingValid
  imodintro
  iintro %m %al %hm
  exact False.elim (Nat.not_lt.mpr (h m al hm.1) hm.2)

/-- (Item 3, 2026-11-28) The empty history has no dangling snapshot record. -/
theorem walDanglingValid_nil (cl : Cluster) (sl : Option GName) : ⊢ walDanglingValid (GF := GF) cl sl [] := by
  exact walDanglingValid_of_noDangling cl sl [] (by
    intro m al hm
    simp [walLive] at hm)

/-- (Item 3, 2026-11-28) **The body's certificates give each crash prefix's dangling records valid**: a
dangling snapshot record of a prefix `Hs.take j` (`n ≤ j`) is in the base's history `Hs.take k`, where it
is dangling too (the base's last commit is at most the prefix's, `CertBaseK`), or after `k`, where it is
certified (`walHistCerts`). The producer of the stop image's and the crash image's `walDanglingValid`. -/
theorem walHistCertsK_dangling (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n j : Nat)
    (hnj : n ≤ j) (hj : j ≤ Hs.length) :
    walHistCertsK (GF := GF) cl sl sd Hs n ⊢ walDanglingValid cl sl (Hs.take j) := by
  iintro #Hk
  iunfold walHistCertsK at Hk
  icases Hk with ⟨%σ0, %k, %Hb, -, -, #Hc, #Hdk, #Hrs⟩
  obtain ⟨hkn, hb⟩ := Hb
  have hmono := hb.2.2.1 j (by omega) hj
  iunfold walDanglingValid at Hdk
  iunfold walHistCerts at Hc
  iunfold walDanglingValid
  imodintro
  iintro %m %al %hm
  obtain ⟨hmem, hlt⟩ := hm
  obtain ⟨d, hd⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
  have hmem' : WalOpG.snap m al ∈ walLive (Hs.take k ++ (Hs.drop k).take d) := by
    rw [← List.take_add, ← hd]; exact hmem
  rcases walLive_snap_append_cases hmem' with h1 | h2
  · iapply Hdk
    ipureintro
    exact ⟨h1, by omega⟩
  · obtain ⟨i, hi0⟩ := List.mem_iff_getElem?.1 h2
    have hid : i < d := by
      have := (List.getElem?_eq_some_iff.1 hi0).1
      simp only [List.length_take] at this
      omega
    have hi : (Hs.drop k)[i]? = some (WalOpG.snap m al) := by
      rw [List.getElem?_take_of_lt hid] at hi0; exact hi0
    ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hi $$ Hc
    iunfold walOpCert at Hv
    icases Hv with ⟨#Hv, -⟩
    iframe Hv
    -- (R3-35, S1) a record after the base above the prefix's commit: its `.snap.db` saved (`walRecvSaved`)
    iunfold walRecvSaved at Hrs
    ihave H := Hrs $$ %(k + i) %m %al %j []
    · ipureintro
      refine ⟨by omega, ?_, by omega, hj, hlt⟩
      rw [← List.getElem?_drop]; exact hi
    iexact H

/-- (Item 3) `walHistCertsK_dangling` at the whole history (the stop's). -/
theorem walHistCertsK_dangling_all (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n : Nat)
    (hn : n ≤ Hs.length) :
    walHistCertsK (GF := GF) cl sl sd Hs n ⊢ walDanglingValid cl sl Hs := by
  iintro #Hk
  ihave #H := walHistCertsK_dangling cl sl sd Hs n Hs.length hn (Nat.le_refl _) $$ Hk
  rw [List.take_length]
  iexact H

/-- `rnPendK` at a pending view, unfolded. -/
theorem rnPendK_some (γn : SrvRaft) (id : w64) (x : CrashNames) (v v0 : WalView) (γb : GName)
    (pos : Nat) :
    rnPendK (GF := GF) γn id x (v, some (v0, γb, pos)) =
      iprop(∃ (n : NodeH) (st st' : NodeDriverState) (ms : List QMsg) (q : Qp),
        savedPropOwn γb DFrac.discard (rnPendRec γn id x v0.S v.S n st st' ms q) ∗
        rnPendRec γn id x v0.S v.S n st st' ms q) := rfl

theorem rnLogLbsK_some (cl : Cluster) (v v0 : WalView) (γb : GName) (pos : Nat) :
    rnLogLbsK (GF := GF) cl (v, some (v0, γb, pos)) =
      iprop(isCommittedLogLb cl v.l ∗ isCommittedLogLb cl v0.l) := rfl

theorem rnLogLbsK_none (cl : Cluster) (v : WalView) :
    rnLogLbsK (GF := GF) cl (v, none) = iprop(isCommittedLogLb cl v.l ∗ True) := rfl

/-- (R3-36, 2026-11-29) **A committed log reaching the records' base, from raft's durable log**: records
`σ` holding raft's durable state `S` have their base at or below their commit, at or below `S`'s; raft's
durable log through `S`'s commit is committed (`raftState_logViewE`) and agrees with `S` (`replayDurAgrees`).
What the crash law's image takes (`wal.crashImage`'s committed-log row), in place of the handed log, which
a revived dangling snapshot record can be above (R3-34). -/
theorem raftState_commitLog [StorageModel GF] (cl : Cluster) (id : w64) (S : RaftState) (σ : StorContents)
    (N : Namespace) (Em : CoPset) (hEm : ↑N ⊆ Em) (hS : StorageHoldsHF S σ) :
    isCluster (GF := GF) cl N ∗ raftState cl id S ⊢ |={Em}=>
      raftState cl id S ∗ ∃ l : List LogEntry, isCommittedLogLb cl l ∗ ⌜σ.b ≤ l.length ∧ DurAgrees S l⌝ := by
  iintro ⟨#Hcl, HrS⟩
  imod raftState_logViewE cl id S N Em hEm $$ [Hcl HrS] with ⟨HrS, %fp, %hf, -, #Hc⟩
  · iframe Hcl HrS
  imodintro
  iframe HrS
  iexists strip ((fp ++ S.ents).take (uint.nat S.commit))
  iframe Hc
  ipureintro
  have hlen : (strip ((fp ++ S.ents).take (uint.nat S.commit))).length = uint.nat S.commit := by
    simp only [strip, List.length_map, List.length_take, Nat.min_eq_left hf.2.2]
  refine ⟨?_, replayDurAgrees S fp _ hf.1 hf.2.1 (List.prefix_refl _)⟩
  rw [hlen]
  have h1 := hS.2.2.2.2.2.1
  have h2 := hS.2.2.2.2.2.2.1
  omega

/-- (C11) **The crash, with the WAL slot's facts** (`rnDurK_crashW.law`; see its statement). -/
theorem rnDurK_crashWF_law_holds : rnDurK_crashWF.law (GF := GF) := by
  intro γn id νk h E Φ hE hE2 hE3
  letI := srvStor (GF := GF) γn
  iintro #Hinv #Hcl Hlc #Hcr Htk Hct Hwal
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, #Hacc⟩
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨-, -, #Hcrash, -⟩
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨Hs, Ha, Ho, #Htn⟩)
  rotate_left
  · -- the stop had taken the records
    imod Hclose $$ [Hs Ha Ho] with -
    · inext; iright; iframe Hs Ha Ho Htn
    imodintro; iright; iunfold rnTakenK; iexact Htn
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv, Hcm, Htn, Hr, Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft, #Hrc, #Hbc,
    Hslot⟩
  obtain ⟨Hview, Hpo, Hho, Hrk, Hfloor⟩ := Hp
  have Hho0 := Hho
  obtain ⟨⟨-, -, Hcrh, Hhr, -, Hcm⟩, -⟩ := Hho0
  icases Hraft with (⟨HrS, Hpend⟩ | ⟨-, Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  -- (C11) the slot's facts, the slot kept
  icases Hslot with ⟨Hslot, Hcmt⟩
  ihave #Hfacts := walSlotFacts_of γn.cl νk Hs $$ Hrc
  -- (I-W; G5) the keep's commit bound frozen at the crash
  imod (walCommitK_freeze νk Hs n) $$ [Hcmt] with ⟨Hcmt, Hfz⟩
  · iframe Hcmt Hcr
  icases Hfz with ⟨%c, #Hfz, %hcb⟩
  -- (I-W; WAL lead 65) the handed log frozen at the crash: a non-empty lower bound makes the synced prefix write a
  -- record (`histOk_entL_nz`, both pending cuts)
  imod (walCmK_freeze νk (entL vk)) $$ [Hcm] with ⟨Hcm, #Hcmf⟩
  · iframe Hcm Hcr
  ihave #Hnz : □ (walHandedNz νk.ν -∗ ⌜Robust.walNz (Hs.take n) ≠ []⌝) $$ []
  · imodintro
    unfold walHandedNz walCommitLb
    iintro ⟨%l, #Hl, %hl⟩
    ihave %hp := rnCmFrozen_lb νk.ν.cm (entL vk) l $$ Hcmf Hl
    ipureintro
    refine histOk_entL_nz Hho Hpo Hview.2.2.2.2.1 (fun h0 => hl ?_)
    rw [h0] at hp; exact List.prefix_nil.mp hp
  -- the WAL's crash, with the history read in place at the owner (its crash clause, given the body's half)
  ihave Hcb : (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
      ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) $$ [Hfz]
  · iexists c; iframe Hfz; ipureintro
    exact ⟨hcb, Hcm, Hho.1.1, fun k h1 h2 => let ⟨σ0, h0, _⟩ := Hcrh k h1 h2; ⟨σ0, h0⟩⟩
  imod Hcrash $$ %(E \ ↑rnDurKN) %Hs
      %(iprop(∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
        ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
            walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
          Φ (Hs.take j) σ)) [] Hr [Hwal Hcb]
    with ⟨Hr, %j, %Hj, HΦ⟩
  · ipureintro; exact hE3
  · iintro Hh
    iapply Hwal $$ %Hs %n %(fun hz => snapLone_of_histOk (hz ▸ Hho)) %(fun hz => snapLone_of_histOk_blank Hho hz) Hfacts %Hfloor Hhc Hcb Hnz Hbc Hh Hsy
  obtain ⟨hnj, hjl⟩ := Hj
  obtain ⟨σ'', hrd, hok⟩ := Hcrh j hnj hjl
  -- (row 3's F1, R3-31 2026-11-29) the crash prefix's reader commit-le, `HistReadOk`'s at `j`
  -- (R3-38) and its saved commits monotone, `HistOkK`'s of the whole history, prefix-closed
  have hrd2 : walRead (Hs.take j) = some σ'' ∧ walCommitLe (Hs.take j) ∧ walCommitMono (Hs.take j) ∧
      walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j) :=
    ⟨hrd, Hhr.2 j hnj hjl, walCommitMono_take Hcm j, walIdxLe_take Hhr.1 j, SnapPos_take j Hho.2.2⟩
  ihave HΦ := HΦ $$ %σ'' %hrd2
  have hrf : walReadFacts σ'' :=
    walReadFacts_of_read hrd (walIdxLe_take Hhr.1 j) (Hhr.2 j hnj hjl)
  -- the image's certificate
  ihave ⟨#Hcert, #Hsdur⟩ := walHistCertsK_snapCert γn.cl (γn.snapLoc id) νk.sd Hs n j σ'' hnj hjl hrd $$ Hhc
  -- (item 3, 2026-11-28) the crashed prefix's dangling snapshot records valid, for the crash image
  ihave #Hdg := walHistCertsK_dangling γn.cl (γn.snapLoc id) νk.sd Hs n j hnj hjl $$ Hhc
  -- close with the crash's side
  imod Hclose $$ [Hv Hcm Htn Hr Hhh Htk Hslot Hcmt] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists vk, σ, Hs, n, fv
    iframe Hv Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hrc Hbc
    isplitr
    · ipureintro; exact ⟨Hview, Hpo, Hho, Hrk, Hfloor⟩
    isplitl [Htk]
    · iright; iframe Hcr Htk
    iframe Hslot Hcmt
  have hN : ↑srvClusterN ⊆ E := fun p hp => (Iris.Std.LawfulSet.mem_diff.1 (hE2 p hp)).1
  obtain ⟨v, pb⟩ := vk
  cases pb with
  | none =>
    dsimp only [durOf]
    imod nodeCrash γn.cl srvClusterN id νk.x E hN $$ Hcl Hcr Hct with Hvac
    have hS : ImgOk v.S v.l σ'' := hok
    imod raftState_commitLog γn.cl id v.S σ'' srvClusterN E hN hS $$ [Hcl HrS] with ⟨HrS, %l, #Hl, %Hla⟩
    · iframe Hcl HrS
    imodintro
    ileft
    iexists v.S, σ'', l, Hs.take j
    iframe HΦ Hvac Hcert Hsdur Hdg Hl HrS
    ipureintro
    exact ⟨hS, Hla.1, Hla.2, hrf, hrd⟩
  | some p =>
    obtain ⟨v0, γb, pos⟩ := p
    dsimp only [durOf]
    rw [rnLogLbsK_some]
    icases Hlb with ⟨Hl, Hl0⟩
    simp only [crashOk] at hok
    by_cases hjp : j ≤ pos
    rotate_left
    · rw [if_neg hjp] at hok
      -- the image holds the batch: a crash enters it
      rw [rnPendK_some]
      icases Hpend with ⟨%nd, %st, %st', %ms, %q, -, Hrec⟩
      iunfold rnPendRec at Hrec
      icases Hrec with ⟨#Harm, Hent, Hrun, %Hst⟩
      obtain ⟨Hst1, Hst2⟩ := Hst
      ihave HrS : raftState γn.cl id st.durable $$ [HrS]
      · rw [Hst1]; iexact HrS
      imod readyCrashEnter nd γn.cl srvClusterN id st st' ms νk.x q E hN $$ Hcr Hct Harm Hrun Hent HrS
        with ⟨HrS, Hvac⟩
      ihave HrS : raftState γn.cl id v.S $$ [HrS]
      · rw [← Hst2]; iexact HrS
      imod raftState_commitLog γn.cl id v.S σ'' srvClusterN E hN hok $$ [Hcl HrS] with ⟨HrS, %l, #Hl', %Hla⟩
      · iframe Hcl HrS
      imodintro
      ileft
      iexists v.S, σ'', l, Hs.take j
      iframe HΦ Hvac Hcert Hsdur Hdg Hl' HrS
      ipureintro
      exact ⟨hok, Hla.1, Hla.2, hrf, hrd⟩
    · -- the image holds the state before it: a crash drops it
      rw [if_pos hjp] at hok
      imod nodeCrash γn.cl srvClusterN id νk.x E hN $$ Hcl Hcr Hct with Hvac
      imod raftState_commitLog γn.cl id v0.S σ'' srvClusterN E hN hok $$ [Hcl HrS] with ⟨HrS, %l, #Hl', %Hla⟩
      · iframe Hcl HrS
      imodintro
      ileft
      iexists v0.S, σ'', l, Hs.take j
      iframe HΦ Hvac Hcert Hsdur Hdg Hl' HrS
      ipureintro
      exact ⟨hok, Hla.1, Hla.2, hrf, hrd⟩

theorem rnDurK_crashW_law_holds : rnDurK_crashW.law (GF := GF) := by
  intro γn id νk h E Φ hE hE2 hE3
  iintro #Hinv #Hcl Hlc #Hcr Htk Hct Hwal
  iapply (rnDurK_crashWF_law_holds γn id νk h E Φ hE hE2 hE3) $$ Hinv Hcl Hlc Hcr Htk Hct
  iintro %Hs %n %hz %_ Hfacts - Hhc Hcb Hnz Hbc Hr Hsy
  iapply Hwal $$ %Hs %n %hz Hfacts Hhc Hcb Hnz Hbc Hr Hsy

/-- **The crash** (`rnDurK_crash.law`; see its statement): `rnDurK_crashW.law`'s, the slot's facts unused. -/
theorem rnDurK_crash_law_holds : rnDurK_crash.law (GF := GF) := by
  intro γn id νk h E Φ hE hE2 hE3
  iintro #Hinv #Hcl Hlc #Hcr Htk Hct Hwal
  iapply (rnDurK_crashW_law_holds γn id νk h E Φ hE hE2 hE3) $$ Hinv Hcl Hlc Hcr Htk Hct
  iintro %Hs %n %hz - - - - Hbc Hr Hsy
  iapply Hwal $$ %Hs %n %hz Hbc Hr Hsy

end defs

end EtcdGrove
end Perennial
