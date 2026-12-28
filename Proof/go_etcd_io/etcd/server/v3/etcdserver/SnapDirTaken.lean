/-
**A crash while a file is out of the snapshot directory** (2026-12-28; lean-first, a defs module beside `SnapDirRaw.lean`).
What a store that took `<i>.snap.db` to rename it onto the backend's `db` knows after a crash, from its ticket and its share
of the claim on `db`. For any store and any `SnapRel`.

* `snapDir_crashHeld`: the rename had not taken effect. The file is at its name.
* `snapDir_crashMoved`: it had, at the log entry `(x, e)`, and was not known to be durable. Three outcomes:
  - the crash kept the rename: `db` is the taken file, and at the name there is no directory (a later save may have linked
    a file there);
  - it lost the rename and any later link: `db` is the old file, and the taken file is at its name again;
  - it lost the rename and kept a later link: `db` is the old file, the taken file has no name, and at `<i>.snap.db` is the
    file the later save linked, another image of the same index (`img`). So the data put back may differ from the data taken.

The rename is kept or lost for both names together: they are read against one kept set (`crashRest_region'`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapCrash

open Iris Iris.BI Iris.ProofMode Fs backend

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem valAfter_log_drop (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat) (e : Fs.LogEntry) (c : Ents)
    (hK : ¬ K x) : (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [ite_eq_right (by simp [hK])]
  simp

theorem valAfter_log_keep (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat) (e : Fs.LogEntry) (c : Ents)
    (hK : K x) (hw : e.op.Writes j b) : (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [ite_eq_left (by simp [hK, hw])]
  simp

theorem crashLeaves_le {h : NamesH} {j : Ino} {b : GoString} {P : Option Node → Prop} {n n' : Nat} (hle : n ≤ n')
    (hc : CrashLeaves h j b P n) : CrashLeaves h j b P n' :=
  fun K hK => hc K (fun xe hxe hlt => hK xe hxe (Nat.lt_of_lt_of_le hlt hle))

/-- **The rename's two names after a crash**, the source's possibly linked again after the rename (`movedHist`). -/
theorem moved_pair {h h' h0 : NamesH} {js jd : Ino} {b bd : GoString} {is i0 : Ino} {n x : Nat} {e : Fs.LogEntry}
    {cd : Ents} {m' : Tree} (hm : movedHist js b h x e h') (hc : CrashLeaves h js b (durNamed is) n)
    (hd : CrashLeaves h0 jd bd (durNamed i0) n) (hwd : e.op.Writes jd bd)
    (hcd : cd !! bd = some (.file is))
    (hr : RegionCrashed [(js, .only [b], h'), (jd, .only [bd], h0.log x e cd)] n m') :
    (m'.entry jd bd = some (.file i0) ∧ (m'.entry js b = some (.file is) ∨
        ∃ i' : Ino, m'.entry js b = some (.file i') ∧ h'.cur !! b = some (.file i'))) ∨
      (m'.entry jd bd = some (.file is) ∧ notDir (m'.entry js b)) := by
  have hnd := (movedHist_notDir js b h h' is x n e hm hc).2
  obtain ⟨K, -, hK, hv⟩ := hr
  have m1 : ((js, .only [b], h') : Claim) ∈ [(js, .only [b], h'), (jd, .only [bd], h0.log x e cd)] := by simp
  have m2 : ((jd, .only [bd], h0.log x e cd) : Claim) ∈
      [(js, .only [b], h'), (jd, .only [bd], h0.log x e cd)] := by simp
  have v1 := hv _ m1 b (by simp [NameSet.Mem])
  have v2 := hv _ m2 bd (by simp [NameSet.Mem])
  simp only at v1 v2
  have hK1 : ∀ xe ∈ h'.ents, xe.1 < n → K xe.1 := fun xe hxe hlt => hK _ m1 xe.1 xe.2.1 xe.2.2 hxe hlt
  rw [v1, v2]
  by_cases hx : K x
  · right
    rw [valAfter_log_keep _ _ _ _ _ _ _ hx hwd]
    exact ⟨hcd, hnd K hK1⟩
  left
  rw [valAfter_log_drop _ _ _ _ _ _ _ hx]
  refine ⟨hd K (fun xe hxe hlt => hK _ m2 xe.1 xe.2.1 xe.2.2 (by simp [NamesH.log, hxe]) hlt), ?_⟩
  rcases hm with rfl | ⟨y, e', i', -, hw', rfl⟩
  · left
    rw [valAfter_log_drop _ _ _ _ _ _ _ hx]
    exact hc K (fun xe hxe hlt => hK1 xe (by simp [NamesH.log, hxe]) hlt)
  by_cases hy : K y
  · right
    refine ⟨i', ?_, by simp [NamesH.log]⟩
    rw [valAfter_log_keep _ _ _ _ _ _ _ hy hw']
    simp
  · left
    rw [valAfter_log_drop _ _ _ _ _ _ _ hy, valAfter_log_drop _ _ _ _ _ _ _ hx]
    exact hc K (fun xe hxe hlt => hK1 xe (by simp [NamesH.log, hxe]) hlt)

end pure

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable [sem : go.Semantics]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [nec : FsNoErrAll]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **A moved file's slot, across the crash** (see the file header). -/
theorem takenMoved_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (sd : GoString) (img : w64 → Data → IProp GF) (Rm : SnapRel GF) (i : w64) (J : Ino)
    (h : NamesH) (is : Ino) (D : Data) (x : Nat) (e : Fs.LogEntry) (jd i0 : Ino) (bd : GoString) (dq : DFrac)
    (h0 : NamesH) (cd : Ents) (hwd : e.op.Writes jd bd) (hcd : cd !! bd = some (.file is)) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      takenMoved (hG := ⟨G, L⟩) sd img Rm i J h is D x e -∗
      osNames (L := L) jd (.only [bd]) dq (h0.log x e cd) -∗ nameCrash (hG := ⟨G, L⟩) h0 jd bd (durNamed i0) -∗
      fileHoldsMDurS (hG := ⟨G, L⟩) is D ={⊤}=∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
      osNames (L := L) jd (.only [bd]) dq (h0.log x e cd) ∗ Rm.hold i ∗ □ img i D ∗
      ((∃ D' : Data, ⌜V'.now.entry jd bd = some (.file i0)⌝ ∗ reviveG (hG := ⟨G, L⟩) J V' img (some (i, D'))) ∨
        (⌜V'.now.entry jd bd = some (.file is) ∧ notDir (V'.now.entry J (snap.snapDBName i))⌝ ∗
          fileHoldsMDurS (hG := ⟨G, L⟩) is D)) := by
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  unfold takenMoved
  simp only [onFs_some hfs]
  iintro #Hsh Hcr ⟨⟨%h', Hc, %hm, #Hnc, Hf⟩, #Hi, Hh⟩ Hnd #Hnd0 Hfile
  iunfold snapClaim at Hc
  icases Hc with ⟨%R0, %d, %dq', %qc, %hp, -, -, -, -, Hn⟩
  iunfold nameCrash at Hnc Hnd0
  icases Hnc with ⟨%n1, #Hlb1, %hc1⟩
  icases Hnd0 with ⟨%n2, #Hlb2, %hc2⟩
  ihave #Hlb : osCommitLb (L := L) (max n1 n2) $$ []
  · by_cases hle : n1 ≤ n2
    · rw [Nat.max_eq_right hle]; iexact Hlb2
    · rw [Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hle))]; iexact Hlb1
  imod crashRest_region' Q L L' Dl tt V' R
      [((J, .only [snap.snapDBName i], h'), DFrac.own 1), ((jd, .only [bd], h0.log x e cd), dq)]
      (max n1 n2) ⊤ CoPset.subseteq_top $$ Hsh Hcr [Hn Hnd] Hlb with ⟨%hrc, Hcr, Hcl⟩
  · unfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hn]; · iexact Hn
    iapply BigSepL.bigSepL_singleton.2
    iexact Hnd
  unfold osClaims
  icases BigSepL.bigSepL_cons.1 $$ Hcl with ⟨-, Hcl⟩
  ihave Hnd := BigSepL.bigSepL_singleton.1 $$ Hcl
  simp only [List.map_cons, List.map_nil] at hrc
  have hpair := moved_pair hm.2 (crashLeaves_le (Nat.le_max_left _ _) hc1) (crashLeaves_le (Nat.le_max_right _ _) hc2)
    hwd hcd hrc
  imodintro
  iframe Hcr Hnd Hh
  isplitr; · iexact Hi
  rcases hpair with ⟨hdb, hs | ⟨i', hs, hcur⟩⟩ | ⟨hdb, hs⟩
  · ileft
    iexists D
    isplitr; · ipureintro; exact hdb
    iunfold reviveG
    iexists is
    isplitr; · ipureintro; exact hs
    isplitl [Hfile]; · iexact Hfile
    iexact Hi
  · ileft
    icases Hf with (%hn | ⟨%i1, %D', %hs1, Hf, #Hi'⟩)
    · exact absurd (hn.symm.trans hcur) (by simp)
    have he : i1 = i' := by
      have := hs1.symm.trans hcur
      simpa using this
    subst he
    iexists D'
    isplitr; · ipureintro; exact hdb
    iunfold reviveG
    iexists i1
    isplitr; · ipureintro; exact hs
    isplitl [Hf]; · iexact Hf
    iexact Hi'
  · iright
    iframe Hfile
    ipureintro; exact ⟨hdb, hs⟩

/-- **A crash with the file taken, before its rename** (see the file header): the crash law's first half, with the file and
the hold for its owner. -/
theorem snapDir_crashHeld (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (γd γt : GName) (img : w64 → Data → IProp GF) (Rm : SnapRel GF)
    (hJ : lookupH R V' sd = some (.dir J)) (i : w64) (J0 : Ino) (h : NamesH) (is : Ino) (D : Data) :
    ⊢ £ 1 -∗ keepInput L sd γd γt img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      readPath L R V' sd (⊤ \ ↑snapDirN) -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      snapTicket (hG := ⟨G, L⟩) γt i ((J0, h, is, D), none) ={⊤}=∗
      ∃ (M : GMap w64 Data) (E : GMap w64 Unit),
        dirLeft (hG := ⟨G, L⟩) R sd γd img Rm.rm J V' M E (some i) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗ Rm.hold i ∗
        reviveG (hG := ⟨G, L⟩) J V' img (some (i, D)) := by
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hlc Hk #Hcd Hp #Hsh Hcr Ht
  imod snapDir_crashOpen Q L L' Dl tt V' R J sd γd γt img Rm hJ $$ Hlc Hk Hcd Hp Hsh Hcr
    with ⟨%M, %E, %o, Hl, Hout, Hcr⟩
  icases takeLeft_ticket (hG := ⟨G, L⟩) sd img Rm J V' γt o i _ $$ [$Hout $Ht] with ⟨%ho, Hs, %hc⟩
  subst ho
  ihave Hs := (show takenSlot (hG := ⟨G, L⟩) sd img Rm i ((J0, h, is, D), none) ⊢
    takenHeld (hG := ⟨G, L⟩) sd img Rm i J0 h is D from .rfl) $$ Hs
  iunfold takenHeld at Hs
  isimp only [onFs_some hfs] at Hs
  icases Hs with ⟨⟨-, -, Hf⟩, #Hi, Hh⟩
  imodintro
  iexists M, E
  iframe Hcr Hh
  isplitl [Hl]; · isimp only [Option.map_some] at Hl; iexact Hl
  iunfold reviveG
  iexists is
  isplitr; · ipureintro; exact hc.2
  isplitl [Hf]; · iexact Hf
  iexact Hi

/-- **A crash with the rename in flight** (see the file header): the crash law's first half, the hold for its owner, and
the three outcomes. `ko` is what goes back into the directory (`snapDir_crashFin`). -/
theorem snapDir_crashMoved (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino) (tt : Bool)
    (V' : Hist) (R : Roots) (J : Ino) (sd : GoString) (γd γt : GName) (img : w64 → Data → IProp GF) (Rm : SnapRel GF)
    (hJ : lookupH R V' sd = some (.dir J)) (i : w64) (J0 : Ino) (h : NamesH) (is : Ino) (D : Data) (x : Nat)
    (e : Fs.LogEntry) (jd i0 : Ino) (bd : GoString) (dq : DFrac) (h0 : NamesH) (cd : Ents)
    (hwd : e.op.Writes jd bd) (hcd : cd !! bd = some (.file is)) :
    ⊢ £ 1 -∗ keepInput L sd γd γt img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      readPath L R V' sd (⊤ \ ↑snapDirN) -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      snapTicket (hG := ⟨G, L⟩) γt i ((J0, h, is, D), some (x, e)) -∗
      osNames (L := L) jd (.only [bd]) dq (h0.log x e cd) -∗ nameCrash (hG := ⟨G, L⟩) h0 jd bd (durNamed i0) -∗
      fileHoldsMDurS (hG := ⟨G, L⟩) is D ={⊤}=∗
      ∃ (M : GMap w64 Data) (E : GMap w64 Unit) (ko : Option (w64 × Data)),
        dirLeft (hG := ⟨G, L⟩) R sd γd img Rm.rm J V' M E (some i) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' ∗
        osNames (L := L) jd (.only [bd]) dq (h0.log x e cd) ∗ Rm.hold i ∗ □ img i D ∗
        reviveG (hG := ⟨G, L⟩) J V' img ko ∗
        (⌜V'.now.entry jd bd = some (.file i0) ∧ ∃ D' : Data, ko = some (i, D')⌝ ∨
          (⌜V'.now.entry jd bd = some (.file is) ∧ ko = none⌝ ∗ fileHoldsMDurS (hG := ⟨G, L⟩) is D)) := by
  iintro Hlc Hk #Hcd Hp #Hsh Hcr Ht Hnd #Hnd0 Hfile
  imod snapDir_crashOpen Q L L' Dl tt V' R J sd γd γt img Rm hJ $$ Hlc Hk Hcd Hp Hsh Hcr
    with ⟨%M, %E, %o, Hl, Hout, Hcr⟩
  icases takeLeft_ticket (hG := ⟨G, L⟩) sd img Rm J V' γt o i _ $$ [$Hout $Ht] with ⟨%ho, Hs, %hc⟩
  subst ho
  have hj : J0 = J := hc.1
  subst hj
  ihave Hs := (show takenSlot (hG := ⟨G, L⟩) sd img Rm i ((J0, h, is, D), some (x, e)) ⊢
    takenMoved (hG := ⟨G, L⟩) sd img Rm i J0 h is D x e from .rfl) $$ Hs
  imod takenMoved_crash Q L L' Dl tt V' R sd img Rm i J0 h is D x e jd i0 bd dq h0 cd hwd hcd
    $$ Hsh Hcr Hs Hnd Hnd0 Hfile with ⟨Hcr, Hnd, Hh, #Hi, Hr⟩
  imodintro
  icases Hr with (⟨%D', %hdb, Hr⟩ | ⟨%hdb, Hfile⟩)
  · iexists M, E, some (i, D')
    iframe Hcr Hnd Hh
    isplitl [Hl]; · isimp only [Option.map_some] at Hl; iexact Hl
    isplitr; · iexact Hi
    isplitl [Hr]; · iexact Hr
    ileft; ipureintro; exact ⟨hdb, D', rfl⟩
  · iexists M, E, none
    iframe Hcr Hnd Hh
    isplitl [Hl]; · isimp only [Option.map_some] at Hl; iexact Hl
    isplitr; · iexact Hi
    isplitr; · iunfold reviveG; iempintro
    iright
    iframe Hfile
    ipureintro; exact ⟨hdb.1, rfl⟩

end crash

end snapCrash
end EtcdGrove
end Perennial

end
