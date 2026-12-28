/-
**The repair of `snap.Snapshotter.SaveDBFrom.implOk` and `ReleaseSnapDBs.implOk`: the new texts, elaborated**
(2026-12-28; a proposal, not built and imported by nothing). The names end in `N`; in place they lose the `N`.

`Hx i` ("the hold") is a new parameter beside `Rm`: an exclusive resource that contradicts `Rm i`. The taker of index
`i` deposits it in the directory's invariant at the take and gets it back once its rename is durable.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__ReleaseSnapDBs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__SaveDBFrom

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs snap backend go_etcd_io.raft.v3

/-! ## 1. The snapshot directory (`rafthttp/Net.lean`) -/

section dir
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A taken file's state**: the directory `J`, the name's history `h` at the take, the file's inode and its image;
and, once the rename has taken effect, its log entry `(x, e)`. -/
abbrev TakeSt : Type := (Ino × NamesH × Ino × backend.Data) × Option (Nat × Fs.LogEntry)

/-- The whole claim on `sd`'s name of index `i`, in the directory `J`, at the history `h`. -/
def snapClaim [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (sd : GoString) (i : w64) (J : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac) (qc : Qp),
    ⌜snapDBPath sd i = child d (snapDBName i) ∧ NameOk (snapDBName i) ∧ PathFits (snapDBPath sd i)⌝ ∗ osInv ∗
    osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
    osNames J (.only [snapDBName i]) (DFrac.own 1) h)

/-- **Held**: half of the name's claim (the taker has the other), its crash promise, the file, its image and the hold. -/
def snapSlotHeld (sd : GoString) (img : w64 → backend.Data → IProp GF) (Hx : w64 → IProp GF) (i : w64)
    (J : Ino) (h : NamesH) (is : Ino) (D : backend.Data) : IProp GF :=
  iprop(onFs iprop(nameAtFQH (snapDBPath sd i) (1 : Qp).half J (snapDBName i) h is ∗
      nameCrash h J (snapDBName i) (durNamed is) ∗ bbolt.fileHoldsMDurS is D) ∗ □ img i D ∗ Hx i)

/-- The history of a moved file's name: the rename's entry deleted it; a later save may have linked one file there. -/
def movedHist (J : Ino) (b : GoString) (h : NamesH) (x : Nat) (e : Fs.LogEntry) (h' : NamesH) : Prop :=
  h' = h.log x e (GMap.delete b h.cur) ∨
  ∃ (y : Nat) (e' : Fs.LogEntry) (i' : Ino), x < y ∧ e'.op.Writes J b ∧
    h' = (h.log x e (GMap.delete b h.cur)).log y e' (<[b := .file i']> (GMap.delete b h.cur))

/-- **Moved**: the rename took effect and is not known to be durable. The whole claim is back, with the file that a later
save linked, if any, and its image; and the hold. The renamed file itself is its new owner's. -/
def snapSlotMoved (sd : GoString) (img : w64 → backend.Data → IProp GF) (Hx : w64 → IProp GF) (i : w64)
    (J : Ino) (h : NamesH) (is : Ino) (D : backend.Data) (x : Nat) (e : Fs.LogEntry) : IProp GF :=
  iprop(onFs iprop(∃ h' : NamesH, snapClaim sd i J h' ∗
      ⌜e.op.Writes J (snapDBName i) ∧ movedHist J (snapDBName i) h x e h'⌝ ∗
      nameCrash h J (snapDBName i) (durNamed is) ∗
      (⌜h'.cur !! snapDBName i = none⌝ ∨ ∃ (i' : Ino) (D' : backend.Data),
        ⌜h'.cur !! snapDBName i = some (.file i')⌝ ∗ bbolt.fileHoldsMDurS i' D' ∗ □ img i D')) ∗ □ img i D ∗ Hx i)

/-- **Gone**: removed, or moved durably. The whole claim, at any history that leaves no directory at the name, now and
after a crash: a later save may have linked a file there, and a release may have removed it. -/
def snapSlotGone (sd : GoString) (Rm : w64 → IProp GF) (i : w64) : IProp GF :=
  iprop(onFs iprop(∃ (J : Ino) (h' : NamesH), snapClaim sd i J h' ∗
      ⌜(∀ K, h'.cur !! snapDBName i ≠ some (.dir K)) ∧
        ∀ Kp K, h'.valAfter J Kp (snapDBName i) ≠ some (.dir K)⌝) ∗ □ Rm i)

def snapSlot (sd : GoString) (img : w64 → backend.Data → IProp GF) (Hx : w64 → IProp GF) (i : w64) (st : TakeSt) :
    IProp GF :=
  match st.2 with
  | none => snapSlotHeld sd img Hx i st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2
  | some (x, e) => snapSlotMoved sd img Hx i st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2 x e

/-- **The hold's two laws**: it is exclusive over all indices (so at most one file is taken at a time), and it
contradicts the removal fact. -/
def holdLaws (Rm Hx : w64 → IProp GF) : IProp GF :=
  iprop(□ (∀ i j, Hx i -∗ Hx j -∗ False) ∗ □ (∀ i, Hx i -∗ Rm i -∗ False))

instance holdLaws_persistent (Rm Hx : w64 → IProp GF) : Persistent (holdLaws Rm Hx) := by
  unfold holdLaws; infer_instance

def snapDirBodyN (sd : GoString) (γd γt : GName) (img : w64 → backend.Data → IProp GF) (Rm Hx : w64 → IProp GF) :
    IProp GF :=
  iprop(∃ (M : GMap w64 backend.Data) (E F G : GMap w64 Unit) (T : GMap w64 TakeSt),
    ghostMapAuth γd 1 E ∗ ghostMapAuth γt 1 T ∗
    ⌜∀ i, F.lookup i ≠ none ↔ (E.lookup i = none ∧ M.lookup i = none)⌝ ∗
    -- every index saved and not in `M` is taken (`T`) or gone (`G`), and not both
    ⌜∀ i, (T.lookup i ≠ none ∨ G.lookup i ≠ none) ↔ (E.lookup i ≠ none ∧ M.lookup i = none)⌝ ∗
    ⌜∀ i, T.lookup i ≠ none → G.lookup i = none⌝ ∗
    ([∗map] i ↦ D ∈ M, snapFileAt sd E i D ∗ □ img i D) ∗
    ([∗map] i ↦ _x ∈ F, fileFreeDur (snapDBPath sd i)) ∗
    ([∗map] i ↦ st ∈ T, snapSlot sd img Hx i st) ∗
    ([∗map] i ↦ _x ∈ G, snapSlotGone sd Rm i) ∗
    □ (∀ i, ⌜E.lookup i ≠ none⌝ → snapSaved γd i) ∗ holdLaws Rm Hx)

/-- `snapDirInvK` with `γt` and `Hx`; its first conjunct (the directory's right and the pin) is unchanged. -/
def snapDirInvKN (sd : GoString) (γd γt γk γl γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm Hx : w64 → IProp GF) : IProp GF :=
  iprop((∃ (J : Ino) (h : NamesH),
      (snapDirOwnAt (snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt)) ∨
      (snapDirOwnAtC (snapDBPath sd) J h ∗ snapDirOpen γl ∗
        ghostVar γh (1 : Qp).half (none : SnapPinSt) ∗ snapTouchOwn h)) ∗
    (snapDirBodyN sd γd γt img Rm Hx ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token γk))

def snapDirInvGN (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF) (Rm Hx : w64 → IProp GF) :
    IProp GF :=
  iprop(∃ γk γl γt : GName, inv (snapDirNh γh) (snapDirInvKN sd γd γt γk γl γh img Rm Hx) ∗ snapDirOpen γl)

/-- **The ticket**: the taker's knowledge of its slot (exclusive). -/
def snapTicket (γt : GName) (i : w64) (st : TakeSt) : IProp GF := ghostMapElem γt i (DFrac.own 1) st

/-! ### What the hold gives, by resources alone -/

theorem snapSlot_noRm (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm Hx : w64 → IProp GF) (i : w64)
    (st : TakeSt) : snapSlot (GF := GF) sd img Hx i st ∗ holdLaws Rm Hx ∗ Rm i ⊢ False := by
  obtain ⟨⟨J, h, is, D⟩, o⟩ := st
  cases o with
  | none =>
    unfold snapSlot snapSlotHeld holdLaws
    iintro ⟨⟨-, -, Hh⟩, ⟨-, #Hl⟩, Hr⟩
    iapply Hl $$ %i Hh Hr
  | some xe =>
    obtain ⟨x, e⟩ := xe
    unfold snapSlot snapSlotMoved holdLaws
    iintro ⟨⟨-, -, Hh⟩, ⟨-, #Hl⟩, Hr⟩
    iapply Hl $$ %i Hh Hr

/-- **No release between the take and the durable rename** (the second counterexample's order): whoever holds a ticket of
index `i`, held or moved, has no `Rm i`, which `ReleaseSnapDBs` asks for. -/
theorem snapBody_ticket_noRm (sd : GoString) (γd γt : GName) (img : w64 → backend.Data → IProp GF)
    (Rm Hx : w64 → IProp GF) (i : w64) (st : TakeSt) :
    snapDirBodyN (GF := GF) sd γd γt img Rm Hx ∗ snapTicket γt i st ∗ Rm i ⊢ False := by
  unfold snapDirBodyN snapTicket
  iintro ⟨⟨%M, %E, %F, %G, %T, -, HT, -, -, -, -, -, Hsl, -, -, #Hl⟩, Ht, Hr⟩
  ihave %hT := ghost_map_lookup $$ HT Ht
  icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (s : TakeSt) => snapSlot sd img Hx j s) hT).1 $$ Hsl with ⟨Hs, -⟩
  iapply snapSlot_noRm sd img Rm Hx i st $$ [$Hs $Hl $Hr]

end dir

/-! ### The hold's two instances -/

section holdI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A plain start's: the removal counter's whole authority, at most `i`. -/
def snapHoldM (γm : GName) (i : w64) : IProp GF := iprop(∃ n : Nat, monoNatAuthOwn γm 1 n ∗ ⌜n ≤ uint.nat i⌝)

/-- The robust store's: all of it but a quarter, which the store's floor keeps to know `n`. -/
def dataHold (γrm : GName) (i : w64) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γrm ((1 : Qp).half + (1 : Qp).half.half) n ∗ ⌜n ≤ uint.nat i⌝)

theorem snapHoldM_noRm (γm : GName) (i : w64) :
    snapHoldM (GF := GF) γm i ∗ monoNatLbOwn γm (uint.nat i + 1) ⊢ False := by
  unfold snapHoldM
  iintro ⟨⟨%n, Hn, %hn⟩, Hl⟩
  icases monoNatLbOwn_valid γm 1 n (uint.nat i + 1) $$ Hn Hl with %hv
  exfalso; omega

theorem dataHold_noRm (γrm : GName) (i : w64) :
    dataHold (GF := GF) γrm i ∗ monoNatLbOwn γrm (uint.nat i + 1) ⊢ False := by
  unfold dataHold
  iintro ⟨⟨%n, Hn, %hn⟩, Hl⟩
  icases monoNatLbOwn_valid γrm _ n (uint.nat i + 1) $$ Hn Hl with %hv
  exfalso; omega

/-- Two holds, at any indices, contradict each other: three quarters twice is more than the whole authority. -/
theorem dataHold_excl (γrm : GName) (i j : w64) : dataHold (GF := GF) γrm i ∗ dataHold γrm j ⊢ False := by
  unfold dataHold
  iintro ⟨⟨%n, Hn, -⟩, ⟨%m, Hm, -⟩⟩
  icases monoNatAuthOwn_agree γrm _ _ n m $$ Hn Hm with %hv
  have h1 : ((1 : Qp).half + (1 : Qp).half.half + ((1 : Qp).half + (1 : Qp).half.half) : Qp).val ≤ (1 : Qp).val := hv.1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one] at h1
  exfalso; grind

theorem snapHoldM_excl (γm : GName) (i j : w64) : snapHoldM (GF := GF) γm i ∗ snapHoldM γm j ⊢ False := by
  unfold snapHoldM
  iintro ⟨⟨%n, Hn, -⟩, ⟨%m, Hm, -⟩⟩
  iapply monoNatAuthOwn_exclusive γm n m $$ Hn Hm

end holdI

/-! ## 2. The rename (`storage/backend/RenStep.lean`, `Spec/os/Rename.lean`) -/

section ren
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `renStep`, the source's claim given to the caller **whole and for good** if the rename takes effect: code lends all of
its fraction `c1`, and gets it back only on an outcome with no effect. -/
def renStepN (src dst : GoString) (γ : VDB) (c1 : Qp) (s1 s2 : Option Qp) (j' : Ino) (F Qr : Ino → IProp GF)
    (M : CoPset := osAuMask) : IProp GF :=
  iprop(⌜theFs GF = none⌝ ∨ onFs iprop(∀ (R : Roots) (d bs bt : GoString) (is i0 : Ino) (h h' : NamesH) (l2 : Qp),
    ⌜src = child d bs ∧ dst = child d bt ∧ NameOk bs ∧ NameOk bt ∧ h.cur !! bs = some (.file is) ∧
      h'.cur !! bt = some (.file i0)⌝ -∗
    osNames j' (.only [bs]) (DFrac.own c1) h -∗ osNames j' (.only [bt]) (DFrac.own l2) h' -∗
    F is -∗ osAUnc iprop(osNames j' (.only [bs]) (DFrac.own (fracPlus c1 s1)) h ∗
        osNames j' (.only [bt]) (DFrac.own (fracPlus l2 s2)) h')
      (renFileOut j' j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own (fracPlus c1 s1))
        (DFrac.own (fracPlus l2 s2)))
      (fun o => iprop(logOut (max h.next h'.next) (renFileEnt j' bs j' bt is h') o ∗
        (⌜o = none⌝ -∗ osNames j' (.only [bs]) (DFrac.own c1) h) ∗
        claimOut j' (.only [bt]) (DFrac.own l2) h' (renFileEnt j' bs j' bt is h') (<[bt := .file is]> h'.cur) o ∗
        (⌜o.isSome⌝ -∗ Qr is))) M))

/-- `os.Rename.spec`: the post no longer says that code holds `src` free (`fileFreeQ src c1` is gone). -/
abbrev os.Rename.specN : Prop :=
  ∀ (src dst : GoString) (F : Ino → IProp GF) (γ : VDB) (c1 c2 : Qp) (s1 s2 : Option Qp) (J : Ino) (Qr : Ino → IProp GF),
  parentOf src = parentOf dst → src ≠ dst → fracRest c1 s1 → fracRest c2 s2 →
  {{ fileAtQ (GF := GF) src c1 F ∗ bPathQ γ dst c2 J ∗ renStepN src dst γ c1 s1 s2 J F Qr }}
    (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #src)) (Val #dst))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ ∃ is : Ino, fileAtI dst c2 is J Qr ∗ renamed src dst }}

end ren

/-! ## 3. The robust store's records (`robust/DataRep.lean`) -/

section robust
open Robust
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The removal fact: the counter only. The disjuncts for the take marks (`dataTakeMark`, `dataLMark`) go. -/
def dataRmGN (c : DataN) (g : DataG) (i : w64) : IProp GF :=
  iprop(walBornG g.γbn ∗ monoNatLbOwn c.γrm (uint.nat i + 1))

/-- The lend record: the ticket, held. The file, the claim's half and the certificate are in the directory's slot. -/
def dataLendN (γt : GName) (j : w64) (Js : Ino) (Dj : backend.Data) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ∃ (h : NamesH) (is : Ino), snapTicket γt j ((Js, h, is, Dj), none))

/-- The committed rename's record: the ticket, moved, at the rename's entry `(xr, er)`. -/
def dataRenRecN (cl : DataCl GF) (γt : GName) (jr : w64) (is : Ino) (Ds : backend.Data) (xr : Nat) (er : Fs.LogEntry)
    (j : w64) (Js : Ino) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ⌜j = jr ∧ uint.nat j ≤ cl.idx Ds⌝ ∗
    ∃ h : NamesH, snapTicket γt j ((Js, h, is, Ds), some (xr, er)))

/-- The floor: while a file is lent or its rename is in flight, a quarter of the counter's authority. -/
def dataFloorTN (c : DataN) (g : DataG) (γt : GName) (x : Nat) (Rc : w64 → Ino → IProp GF) : IProp GF :=
  iprop(monoNatAuthOwn c.γix 1 x ∗ ∃ n : Nat, ⌜n ≤ x + 1⌝ ∗
    ((∃ x0 : Nat, monoNatAuthOwn c.γrm 1 n ∗ dataTakeFree g x0 ∗ ⌜x ≤ x0⌝) ∨
      (∃ (j : w64) (Js : Ino) (Dj : backend.Data), dataTakeMark g j Js Dj ∗
        ((monoNatAuthOwn c.γrm (1 : Qp).half.half n ∗ (dataLendN γt j Js Dj ∨ Rc j Js)) ∨
          (monoNatAuthOwn c.γrm 1 n ∗ ⌜uint.nat j + 1 ≤ n⌝))) ∨
      ∃ (x0 : Nat) (j : w64) (Js : Ino) (Dj : backend.Data), monoNatAuthOwn c.γrm (1 : Qp).half.half n ∗
        dataTakeLive g x0 j Dj ∗ ⌜x ≤ x0 ∧ x0 < uint.nat j⌝ ∗ dataLendN γt j Js Dj))

/-- The live install's floor. -/
def dataFloorLRN (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (x : Nat) (j : w64) (is : Ino)
    (Ds : backend.Data) (xr : Nat) (er : Fs.LogEntry) : IProp GF :=
  iprop(monoNatAuthOwn c.γix 1 x ∗ ∃ (n x0 : Nat) (Js : Ino), monoNatAuthOwn c.γrm (1 : Qp).half.half n ∗
    ⌜n ≤ x + 1 ∧ x ≤ x0 ∧ x0 < uint.nat j⌝ ∗ dataTakeLive g x0 j Ds ∗ dataRenRecN cl γt j is Ds xr er j Js)

end robust

/-! ## 4. The two axioms (`api/snap/ImplOk.lean`) -/

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

abbrev snap.Snapshotter.ReleaseSnapDBs.implSpecN (impl : val) : Prop :=
  ∀ (ss sn mp : Loc) (sd : GoString) (dq dq' : DFrac) (md : SnapshotMetadataM) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm Hx : w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter ss sd ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      snapDirInvGN sd γd γh img Rm Hx ∗ snapDirShare γh q ∗
      □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) }}
    (App (App (Val impl) (Val #ss)) (Val #sn))
  {{ RET #GoInterface.nil;
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ snapDirShare γh q }}

abbrev snap.Snapshotter.SaveDBFrom.implSpecN (impl : val) : Prop :=
  ∀ (ss : Loc) (sd : GoString) (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r0 : List w8) (id : w64) (D : backend.Data) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm Hx : w64 → IProp GF) (T : Nat),
  (∀ t, Φ (r0 ++ t) → backend.boltImage t D ∧ backend.boltImageLe t T) →
  {{ isSnapshotter (GF := GF) ss sd ∗ snapDirInvGN sd γd γh img Rm Hx ∗ snapDirShare γh q ∗
      http.streamReaderOk rd Src Pre Φ e ∗ http.ioEOF e ∗ Src r0 ∗ □ img id D ∗ ⧖ T ∗
      ⌜http.copyReadsOnly (GF := GF) rd⌝ }}
    (App (App (App (Val impl) (Val #ss)) (Val #rd)) (Val #id))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); http.errStrOk err ∗ snapDirShare γh q ∗
      ∃ t : List w8, Src (r0 ++ t) ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜Φ (r0 ++ t) ∧ 0 ≤ sint.Z n⌝ ∗ snapSaved γd id) }}

end axioms

#print axioms snapBody_ticket_noRm
#print axioms snapHoldM_noRm
#print axioms dataHold_noRm
#print axioms dataHold_excl
#print axioms snapHoldM_excl

end EtcdGrove
end Perennial
