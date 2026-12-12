/- W80. K1's recovery discriminator and the record test used by Unsaved.
The value of the last read is a separate question from the presence of a record. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.WalLastReadEq
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SegPre
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SavedCommit

@[expose] public section
set_option linter.unusedSectionVars false
namespace Perennial.EtcdGrove.etcd_dist.Skel.RecoverWal
open Perennial.EtcdGrove.Skel.Model
open Perennial.EtcdGrove.Robust (WalMeta walReadsOf walAbsOfHist walNz)
open go_etcd_io.raft.v3

section stopped
variable {P : Params} (w : WalAbsG P.Md (RS P)) (d : DataAbs P)

/-- I-F. One match suffices, even on arbitrary states outside NodeInv. -/
theorem recover_last :
    recover P w d = (match (Perennial.EtcdGrove.Skel.Model.hist w).getLast? with
      | none => some .fresh
      | some σ => (recoverD P σ d).map (MemberDur.image σ)) := by
  cases w with
  | none => rfl
  | made md H m =>
    by_cases h : H = []
    · subst H
      exact recover_made_of_blank allBlank_nil
    · exact recover_made_of_notBlank h

theorem fresh_iff :
    recover P w d = some .fresh ↔ Perennial.EtcdGrove.Skel.Model.hist w = [] := by
  rw [recover_last]
  cases e : (Perennial.EtcdGrove.Skel.Model.hist w).getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp e]
  | some σ =>
    have hn : Perennial.EtcdGrove.Skel.Model.hist w ≠ [] := by intro h; simp [h] at e
    cases recoverD P σ d <;> simp [hn]

end stopped

section concrete
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- I-F. K1 selects fresh exactly when no operation wrote a record. -/
theorem fresh_nz (md : WalMeta) (H : WalHist) (m : Nat) (d : DataAbs skelP) :
    recover skelP (walOf (walAbsOfHist md H m)) d = some .fresh ↔ walNz H = [] := by
  rw [fresh_iff]
  change (walReadsOf H).map rsOf = [] ↔ _
  rw [List.map_eq_nil_iff, ← List.length_eq_zero_iff, Robust.walReadsOf_length,
      List.length_eq_zero_iff]

/-- I-W. A saved snapshot counts even when recovery reads an initial hard state. -/
theorem snap_not_fresh (md : WalMeta) (H : WalHist) (m : Nat) (d : DataAbs skelP)
    (sv : SnapshotMetadataM) (al : Bool) (hs : WalOpG.snap sv al ∈ H) :
    recover skelP (walOf (walAbsOfHist md H m)) d ≠ some .fresh :=
  fun he => Robust.walNz_ne_nil_of_snap hs ((fresh_nz md H m d).mp he)

/-- I-F, I-W. At the actual file history, agree with Unsaved's blank-record predicate.
SnapPos rules out a subsequent save of a zero-index snapshot, which Unsaved ignores. -/
theorem fresh_iff_unsaved (md : WalMeta) (H : List (WalOpG WalEnt)) (m : Nat) (d : DataAbs skelP)
    (hp : SnapPos (walSrvHist H)) :
    recover skelP (walOf (walAbsOfHist md (walSrvHist H) m)) d = some .fresh ↔
      WalFs.walBlank (H.map WalOpG.toM) := by
  rw [fresh_nz]
  constructor
  · exact fun h => WalFs.walBlank_of_nzH (Robust.walNzH_of_srvHist h)
  · intro h
    apply WalKeepR.walNz_srvHist_of
    exact Classical.byContradiction fun hn => WalKeepR.not_walBlank_of_nz hn hp h

/-- I-R, I-W. Project G10's same-member positive durable term through the last read.
This also excludes the failed-read fallback. It does not assert backend availability. -/
theorem read_of_positive_term (md : WalMeta) (H : WalHist) (m : Nat)
    (hp : 0 < uint.Z (walLastRead (walAbsOfHist md H m)).hs.Term') :
    ∃ σ, walRead H = some σ ∧ (walReadsOf H).getLast? = some σ ∧ σ ≠ walFresh ∧
      0 < (rsOf σ).term ∧
      ¬ (∀ x ∈ (walReadsOf H).map rsOf, x.term = 0) ∧
      ∀ d, recover skelP (walOf (walAbsOfHist md H m)) d =
        (recoverD skelP (rsOf σ) d).map (MemberDur.image (rsOf σ)) := by
  have hlast := walLastRead_ofHist md H m
  change 0 < uint.Z ((walReadsOf H).getLast?.getD walFresh).hs.Term' at hp
  change (walReadsOf H).getLast?.getD walFresh = _ at hlast
  cases he : (walReadsOf H).getLast? with
  | none =>
    rw [he] at hp
    exact absurd hp (show ¬ (0 : Int) < 0 from Int.lt_irrefl _)
  | some σ =>
    rw [he] at hp hlast
    change 0 < uint.Z σ.hs.Term' at hp
    have hn : σ ≠ walFresh := by
      rintro rfl
      exact absurd hp (show ¬ (0 : Int) < 0 from Int.lt_irrefl _)
    have ht : 0 < (rsOf σ).term := by
      change 0 < uint.nat σ.hs.Term'
      word
    refine ⟨σ, ?_, rfl, hn, ht, ?_, ?_⟩
    · cases hr : walRead H with
      | none => rw [hr] at hlast; exact absurd hlast hn
      | some τ =>
        rw [hr] at hlast
        exact congrArg some (show σ = τ from hlast).symm
    · intro h
      exact Nat.ne_of_gt ht (h _ (List.mem_map_of_mem (List.mem_of_getLast? he)))
    · intro d
      rw [recover_last]
      have eh : Perennial.EtcdGrove.Skel.Model.hist (walOf (walAbsOfHist md H m)) =
          (walReadsOf H).map rsOf := rfl
      rw [eh, List.getLast?_map, he]
      rfl

/-- I-W, I-R. At the member performing SaveSnapshot, every snapshot record
has an earlier durable hard state. The prefix ends at the physical write,
before any subsequent Save can change the state. -/
def stateBeforeSnap (H : WalHist) : Prop :=
  ∀ A md al, A ++ [WalOpG.snap md al] <+: H → ¬ hsEmptyP (walLastHS A)

theorem stateBeforeSnap_nil : stateBeforeSnap [] := by
  intro A md al hp
  have := hp.length_le
  simp at this

theorem stateBeforeSnap.prefix {A H : WalHist} (h : stateBeforeSnap H) (p : A <+: H) :
    stateBeforeSnap A :=
  fun B md al hp => h B md al (hp.trans p)

/-- I-W. Ordinary Save and Drop preserve the invariant unconditionally.
A snapshot must justify exactly the state at the previous cut. -/
theorem stateBeforeSnap_snoc (H : WalHist) (o : WalOp) :
    stateBeforeSnap (H ++ [o]) ↔ stateBeforeSnap H ∧
      (∀ md al, o = WalOpG.snap md al → ¬ hsEmptyP (walLastHS H)) := by
  constructor
  · intro h
    refine ⟨h.prefix (List.prefix_append ..), ?_⟩
    rintro md al rfl
    exact h H md al (List.prefix_refl _)
  · rintro ⟨h, hw⟩ A md al hp
    by_cases hlen : (A ++ [WalOpG.snap md al]).length ≤ H.length
    · exact h A md al (List.prefix_of_prefix_length_le hp (List.prefix_append ..) hlen)
    have hle := hp.length_le
    have e := hp.eq_of_length (by simp only [List.length_append, List.length_singleton] at hlen hle ⊢; omega)
    have er := congrArg List.reverse e
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
      List.cons.injEq, List.reverse_inj] at er
    rw [er.2]
    exact hw md al er.1.symm

/-- I-W. The hard state survives extensions through the crash cut. -/
theorem stateBeforeSnap.saved {H : WalHist} (h : stateBeforeSnap H)
    {md : SnapshotMetadataM} {al : Bool} (hm : WalOpG.snap md al ∈ H) :
    ¬ hsEmptyP (walLastHS H) := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hm
  apply WalFs.walLastHS_ne_append
  apply h A md al
  exact ⟨B, by simp⟩

/-- I-W, I-R. No crash retaining a snapshot from a protected history reads
a blank hard state. Only prefixes from the actual sync mark need to read. -/
theorem stateBeforeSnap.crash {H : WalHist} {m j : Nat} (h : stateBeforeSnap H)
    (hok : Robust.walOkFrom m H) (hj : m ≤ j) (hl : j ≤ H.length)
    {md : SnapshotMetadataM} {al : Bool} (hm : WalOpG.snap md al ∈ H.take j) :
    ∃ σ, walRead (H.take j) = some σ ∧ (walReadsOf (H.take j)).getLast? = some σ ∧
      ¬ hsEmptyP σ.hs ∧ σ ≠ walFresh := by
  obtain ⟨σ,hr⟩ := Option.isSome_iff_exists.mp (hok j hj hl).1
  have hn := (h.prefix (List.take_prefix j H)).saved hm
  have hh : σ.hs = walLastHS (H.take j) :=
    walReadCut_hs (k := 0) (by simpa [walReadCut] using hr)
  rw [← hh] at hn
  refine ⟨σ,hr,Robust.walReadsOf_getLast? (Robust.walNz_ne_nil_of_snap hm) hr,hn,?_⟩
  rintro rfl
  exact hn ⟨rfl,rfl,rfl⟩

/-- I-W. G10's retained state witness is sufficient for a snapshot at this cut.
An empty subsequent Save keeps that state and a nonempty Save replaces it. -/
theorem stateBeforeSnap.write {H : WalHist} (h : stateBeforeSnap H)
    (hs : WalFs.walHasState H) (md : SnapshotMetadataM) (al : Bool) :
    stateBeforeSnap (H ++ [WalOpG.snap md al]) := by
  refine (stateBeforeSnap_snoc ..).mpr ⟨h, fun _ _ _ => ?_⟩
  obtain ⟨s,es,hm,hn⟩ := hs
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hm
  rw [show A ++ WalOpG.save s es :: B = (A ++ [WalOpG.save s es]) ++ B by simp]
  apply WalFs.walLastHS_ne_append
  simp only [walLastHS, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change ¬ hsEmptyP (phsNext (walLastHS A) s)
  unfold phsNext
  split
  · rename_i he
    exact absurd he hn
  · exact hn

/-- I-W. ReadAll has the same hard state, even when the reader opens at a cut.
For catch-up use the pre-C12 read. No property of a later Save is required. -/
theorem stateBeforeSnap.readAll {H : WalHist} (h : stateBeforeSnap H)
    {md : SnapshotMetadataM} {al : Bool} (hm : WalOpG.snap md al ∈ H)
    {cut : Nat} {s : w64 × w64} {σ : StorContents} (hr : WalEnc.walReadAllOk H cut s σ) :
    ¬ hsEmptyP σ.hs ∧ σ ≠ walFresh := by
  have hn := h.saved hm
  rw [← WalFs.walReadAllOk_hs hr] at hn
  refine ⟨hn, ?_⟩
  rintro rfl
  exact hn ⟨rfl,rfl,rfl⟩

#print axioms stateBeforeSnap.write
#print axioms stateBeforeSnap.readAll
#print axioms fresh_iff_unsaved
#print axioms snap_not_fresh
#print axioms read_of_positive_term
#print axioms stateBeforeSnap_snoc
#print axioms stateBeforeSnap.crash
end concrete
end Perennial.EtcdGrove.etcd_dist.Skel.RecoverWal
