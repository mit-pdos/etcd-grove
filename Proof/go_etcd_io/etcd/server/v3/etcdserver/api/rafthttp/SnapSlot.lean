/-
**A file taken out of the snapshot directory, as the directory keeps it** (2026-12-28; the repair of
`snap.Snapshotter.SaveDBFrom`'s and `ReleaseSnapDBs`'s axioms, `notes/axiom-review/{savedbfrom-relink,
releasesnapdbs-held}.md`). Until then the taker of the file `<i>.snap.db` had the whole claim on its name while the
directory knew only the persistent removal fact `Rm i`. Go's directory still lists the file until the rename, so a
release could remove it, and a second save of the index `i` could link a file at the name once it was moved: neither had
the claim it needs.

The directory now keeps a slot for each index saved and no longer in its files:

* **held** (`takenHeld`): taken, not yet renamed. Half of the name's claim (the taker has the other half), the file, its
  image and the hold.
* **moved** (`takenMoved`): the rename took effect and is not known to be durable. The whole claim, with the file a later
  save linked at the name, if any, and the hold.
* **gone** (`takenGone`): removed, or moved durably. The whole claim and the removal fact.

**The hold** (`SnapRel.hold`): an exclusive resource contradicting the removal fact, which the taker deposits at the take
and gets back once its rename is durable. A release asks for the removal fact, so none runs from the take to the durable
rename. That order is the caller's to prove (it owns the hold, and proves
`SnapRel`'s two laws); nothing here assumes it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStepGive
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Perennial.Ghost.GhostMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend

/-- **What the owner of a snapshot directory says about removing its files** (see the file header). The owner chooses the
removal fact and the hold, and proves the two laws between them. Used as a function, it is the removal fact (`Rm i`). -/
structure SnapRel (GF : BundledGFunctors) where
  /-- **The removal fact** of the index `i`: the owner no longer needs the file `<i>.snap.db`, so it may be removed.
  `ReleaseSnapDBs` asks for it, persistently, for every index below the released one. The server's: its removal counter
  is past `i`. -/
  rm : w64 → IProp GF
  /-- **The hold** of the index `i`: whoever takes the file out to rename it gives this to the directory at the take, and
  gets it back once the rename is durable. The server's: the removal counter's authority, at most `i`. -/
  hold : w64 → IProp GF
  /-- **At most one file is taken at a time**: two holds, of any indices, contradict each other. -/
  hold_excl : ∀ i j : w64, hold i ∗ hold j ⊢ False
  /-- **A taken file is not removed**: the hold and the removal fact of one index contradict each other. -/
  hold_rm : ∀ i : w64, hold i ∗ rm i ⊢ False

instance {GF : BundledGFunctors} : CoeFun (SnapRel GF) (fun _ => w64 → IProp GF) := ⟨SnapRel.rm⟩

/-- **A taken file's state**: the directory `J`, the name's history `h` at the take, the file's inode and its image;
once the rename has taken effect, its log entry `(x, e)`. -/
abbrev TakeSt : Type := (Ino × NamesH × Ino × backend.Data) × Option (Nat × Fs.LogEntry)

/-- **One more entry keeps what every crash leaves of a name**, if the entry leaves it too (`c`, the claim's names after
the entry). -/
theorem crashLeaves_log {h : NamesH} {j : Ino} {b : GoString} {P : Option Node → Prop} {n x : Nat} {e : Fs.LogEntry}
    {c : Ents} (hh : CrashLeaves h j b P n) (hc : P (c !! b)) : CrashLeaves (h.log x e c) j b P n := by
  classical
  intro K hK
  have hK' : ∀ xe ∈ h.ents, xe.1 < n → K xe.1 :=
    fun xe hxe => hK xe (by simp only [NamesH.log]; exact List.mem_append_left _ hxe)
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hw : K x ∧ e.op.Writes j b
  · rw [ite_eq_left (by simpa using hw)]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    exact hc
  · rw [ite_eq_right (by simpa using hw), List.append_nil]
    exact hh K hK'

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The whole claim on `sd`'s name of index `i`, in the directory `J`, at the history `h`. -/
def snapClaim [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (sd : GoString) (i : w64) (J : Ino) (h : NamesH) :
    IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac) (qc : Qp),
    ⌜snap.snapDBPath sd i = child d (snap.snapDBName i) ∧ NameOk (snap.snapDBName i) ∧ PathFits (snap.snapDBPath sd i)⌝ ∗
    osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
    osNames J (.only [snap.snapDBName i]) (DFrac.own 1) h)

/-- **Held** (see the file header). -/
def takenHeld (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (J : Ino) (h : NamesH) (is : Ino) (D : backend.Data) : IProp GF :=
  iprop(onFs iprop(nameAtFQH (snap.snapDBPath sd i) (1 : Qp).half J (snap.snapDBName i) h is ∗
      nameCrash h J (snap.snapDBName i) (durNamed is) ∗ bbolt.fileHoldsMDurS is D) ∗ □ img i D ∗ Rm.hold i)

/-- The history of a moved file's name: the rename's entry deleted it; a later save may have linked one file there. -/
def movedHist (J : Ino) (b : GoString) (h : NamesH) (x : Nat) (e : Fs.LogEntry) (h' : NamesH) : Prop :=
  h' = h.log x e (GMap.delete b h.cur) ∨
  ∃ (y : Nat) (e' : Fs.LogEntry) (i' : Ino), x < y ∧ e'.op.Writes J b ∧
    h' = (h.log x e (GMap.delete b h.cur)).log y e' (<[b := .file i']> (GMap.delete b h.cur))

/-- **Moved** (see the file header). The renamed file itself is its new owner's. -/
def takenMoved (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (J : Ino) (h : NamesH) (is : Ino) (D : backend.Data) (x : Nat) (e : Fs.LogEntry) : IProp GF :=
  iprop(onFs iprop(∃ h' : NamesH, snapClaim sd i J h' ∗
      ⌜e.op.Writes J (snap.snapDBName i) ∧ movedHist J (snap.snapDBName i) h x e h'⌝ ∗
      nameCrash h J (snap.snapDBName i) (durNamed is) ∗
      (⌜h'.cur !! snap.snapDBName i = none⌝ ∨ ∃ (i' : Ino) (D' : backend.Data),
        ⌜h'.cur !! snap.snapDBName i = some (.file i')⌝ ∗ bbolt.fileHoldsMDurS i' D' ∗ □ img i D')) ∗
    □ img i D ∗ Rm.hold i)

/-- A name that holds no directory. -/
def notDir (v : Option Node) : Prop := ∀ K, v ≠ some (.dir K)

/-- **Gone** (see the file header). At any history that leaves no directory at the name, now and after a crash: a later
save may have linked a file there, and a release may have removed it. After a crash that keeps the committed entries
(`nameCrash`), not after every set of kept entries: with a directory at the name in the boot tree, and its `rmdir`
committed before the file was linked, a kept set without the `rmdir` leaves the directory. No crash keeps such a set, and
the claim cannot rule it out. -/
def takenGone (sd : GoString) (Rm : SnapRel GF) (i : w64) : IProp GF :=
  iprop(onFs iprop(∃ (J : Ino) (h' : NamesH), snapClaim sd i J h' ∗
      ⌜notDir (h'.cur !! snap.snapDBName i)⌝ ∗ nameCrash h' J (snap.snapDBName i) notDir) ∗ □ Rm i)

/-- The slot of a taken file, held or moved. -/
def takenSlot (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64) (st : TakeSt) :
    IProp GF :=
  match st.2 with
  | none => takenHeld sd img Rm i st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2
  | some (x, e) => takenMoved sd img Rm i st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2 x e

/-- **The ticket**: the taker's knowledge of its slot (exclusive). -/
def snapTicket (γt : GName) (i : w64) (st : TakeSt) : IProp GF := ghostMapElem γt i (DFrac.own 1) st

instance snapTicket_timeless (γt : GName) (i : w64) (st : TakeSt) : Timeless (snapTicket (GF := GF) γt i st) := by
  unfold snapTicket; infer_instance

/-- A taken file's slot has the hold. -/
theorem takenSlot_hold (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (st : TakeSt) : takenSlot sd img Rm i st ⊢ Rm.hold i := by
  obtain ⟨⟨J, h, is, D⟩, o⟩ := st
  cases o with
  | none =>
    unfold takenSlot takenHeld
    iintro ⟨-, -, Hh⟩; iexact Hh
  | some xe =>
    obtain ⟨x, e⟩ := xe
    unfold takenSlot takenMoved
    iintro ⟨-, -, Hh⟩; iexact Hh

/-- **No removal of a taken file**: the slot and the removal fact contradict each other. -/
theorem takenSlot_noRm (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (st : TakeSt) : takenSlot sd img Rm i st ∗ Rm i ⊢ False := by
  iintro ⟨Hs, Hr⟩
  ihave Hh := takenSlot_hold sd img Rm i st $$ Hs
  iapply Rm.hold_rm i
  iframe Hh Hr

/-- Two taken files contradict each other. -/
theorem takenSlot_excl (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (st : TakeSt) (j : w64) : takenSlot sd img Rm i st ∗ Rm.hold j ⊢ False := by
  iintro ⟨Hs, Hj⟩
  ihave Hh := takenSlot_hold sd img Rm i st $$ Hs
  iapply Rm.hold_excl i j
  iframe Hh Hj

/-- The image's certificate of a taken file. -/
theorem takenSlot_img (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (st : TakeSt) : takenSlot sd img Rm i st ⊢ □ img i st.1.2.2.2 := by
  obtain ⟨⟨J, h, is, D⟩, o⟩ := st
  cases o with
  | none =>
    unfold takenSlot takenHeld
    iintro ⟨-, #Hi, -⟩; iexact Hi
  | some xe =>
    obtain ⟨x, e⟩ := xe
    unfold takenSlot takenMoved
    iintro ⟨-, #Hi, -⟩; iexact Hi

/-! ### The taker's steps on a slot -/

/-- **A saved file's claim in halves**: the directory's (with the file) and the taker's, at the name's one history. -/
theorem fileAtDurS_halves (sd : GoString) (i : w64) (D : backend.Data) :
    fileAtDurS (snap.snapDBPath sd i) D ⊢ |==> ∃ (J : Ino) (h : NamesH) (is : Ino),
      onFs iprop(nameAtFQH (snap.snapDBPath sd i) (1 : Qp).half J (snap.snapDBName i) h is ∗
        nameCrash h J (snap.snapDBName i) (durNamed is) ∗ bbolt.fileHoldsMDurS (GF := GF) is D) ∗
      onFs iprop(nameAtFQH (snap.snapDBPath sd i) (1 : Qp).half J (snap.snapDBName i) h is ∗
        nameCrash h J (snap.snapDBName i) (durNamed is)) := by
  unfold fileAtDurS
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro H; iexfalso; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    iintro Hf
    icases fileAtCrashFS_split (snap.snapDBPath sd i) D durNamed $$ Hf with ⟨%J, %b, %h, %is, Hn, #Hc, Hf⟩
    iunfold nameAtFQH at Hn
    icases Hn with ⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩
    have hb : snap.snapDBName i = b := by
      have h1 := congrArg baseOf (show child sd (snap.snapDBName i) = child d b from hp.1)
      rwa [baseOf_child' _ _ (snap.snapDBName_nameOk i), baseOf_child' _ _ hp.2.1] at h1
    subst hb
    imod osPathS_persist R d dq J $$ Hp with #Hp
    icases (osCallPerm_split (callKey R d) qc.half qc.half).1 $$ [Hcp] with ⟨Hcp1, Hcp2⟩
    · rw [Qp.half_add_half]; iexact Hcp
    icases (osNames_frac J (.only [snap.snapDBName i]) (1 : Qp).half (1 : Qp).half h).1 $$ [Hn] with ⟨Hn1, Hn2⟩
    · rw [Qp.half_add_half]; iexact Hn
    imodintro
    iexists J, h, is
    iframe Hf Hc
    isplitl [Hcp1 Hn1]
    · iunfold nameAtFQH
      iexists R, d, DFrac.discard, qc.half
      iframe Hinv Hsh Hp Hcp1 Hn1
      ipureintro; exact hp
    · iunfold nameAtFQH
      iexists R, d, DFrac.discard, qc.half
      iframe Hinv Hsh Hp Hcp2 Hn2
      ipureintro; exact hp

section steps
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The rename took effect: held → moved.** The whole claim, one entry past the take's history. -/
theorem takenMoved_intro (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (J : Ino) (h : NamesH) (is : Ino) (D : backend.Data) (x : Nat) (e : Fs.LogEntry) (ne : FsNoErrAll)
    (hw : e.op.Writes J (snap.snapDBName i)) :
    snapClaim sd i J (h.log x e (GMap.delete (snap.snapDBName i) h.cur)) ∗
      nameCrash h J (snap.snapDBName i) (durNamed is) ∗ □ img i D ∗ Rm.hold i ⊢
      takenMoved sd img Rm i J h is D x e := by
  have hfs := theFs_eq GF (ne := ne)
  unfold takenMoved
  rw [onFs_some hfs]
  iintro ⟨Hc, Hn, #Hi, Hh⟩
  iframe Hi Hh
  iexists _
  iframe Hc Hn
  isplitr
  · ipureintro; exact ⟨hw, .inl rfl⟩
  ileft
  ipureintro
  simp only [NamesH.log]
  exact GMap.lookup_delete _ _

/-- The crash promise of a moved file's name: no directory. -/
theorem movedHist_notDir (J : Ino) (b : GoString) (h h' : NamesH) (is : Ino) (x n : Nat) (e : Fs.LogEntry)
    (hm : movedHist J b h x e h') (hc : CrashLeaves h J b (durNamed is) n) :
    notDir (h'.cur !! b) ∧ CrashLeaves h' J b notDir n := by
  have h0 : CrashLeaves h J b notDir n := crashLeaves_mono hc (fun v hv K => by rw [hv]; simp)
  have hd : notDir ((GMap.delete b h.cur) !! b) := fun K => by rw [GMap.lookup_delete]; simp
  have h1 := crashLeaves_log (x := x) (e := e) h0 hd
  rcases hm with rfl | ⟨y, e', i', -, -, rfl⟩
  · exact ⟨hd, h1⟩
  · have hi : notDir ((<[b := .file i']> (GMap.delete b h.cur) : Ents) !! b) :=
      fun K => by rw [GMap.lookup_insert]; simp
    exact ⟨hi, crashLeaves_log h1 hi⟩

/-- **The rename is durable: moved → gone.** The taker gets the hold back and turns it into the removal fact (`Rq`: what
it keeps, a raised counter's authority). A file a later save linked at the name stays there, under the whole claim. -/
theorem takenMoved_gone (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (J : Ino) (h : NamesH) (is : Ino) (D : backend.Data) (x : Nat) (e : Fs.LogEntry) (Rq : IProp GF)
    (ne : FsNoErrAll) :
    takenMoved sd img Rm i J h is D x e ∗ (Rm.hold i ==∗ Rq ∗ □ Rm i) ⊢ |==> (takenGone sd Rm i ∗ Rq) := by
  have hfs := theFs_eq GF (ne := ne)
  unfold takenMoved takenGone
  rw [onFs_some hfs, onFs_some hfs]
  iintro ⟨⟨⟨%h', Hc, ⟨%hw, %hm⟩, Hn, -⟩, -, Hh⟩, Hup⟩
  imod Hup $$ Hh with ⟨HRq, #Hr⟩
  imodintro
  iframe HRq Hr
  iexists J, h'
  iframe Hc
  iunfold nameCrash at Hn
  icases Hn with ⟨%n, Hlb, %hcl⟩
  have hnd := movedHist_notDir J (snap.snapDBName i) h h' is x n e hm hcl
  isplitr
  · ipureintro; exact hnd.1
  iunfold nameCrash
  iexists n
  iframe Hlb
  ipureintro; exact hnd.2

end steps

end defs

end EtcdGrove
end Perennial
