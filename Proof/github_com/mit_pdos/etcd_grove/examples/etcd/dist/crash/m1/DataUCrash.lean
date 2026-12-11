/- Lean-first (no Rocq counterpart).

**Milestone 1, the data store's crash** (rows D6, D8; etcd-grove-d4 hSC, 2026-12-11).

* `dataInU` (the crash glue's data input, `WalU.lean`'s `dataIn` on `d4-m1-wal` @ `56e03cbe8a`, stated at
  `Robust.atCtxD`, which is `etcd_dist.atCtx`): what the file system's crash leaves the data root.
* `restDU_crash` (row D8, `BootRest.restTransfer`'s data part): the data directory at rest crosses a crash at the same
  abstract state (I-B, I-F: a crash keeps what closed files hold; `dataIdleU_crash`), the request-id prefix's invariant
  with it (`idPfxInv_crash`, decision R1).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUIdleCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.LendRoots
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)


/-! ## The store's crash, by arms (row D6) -/

@[simp] theorem DataNU.toN_R (c : DataNU) (R : Roots) : (c.toN R).R = R := rfl
@[simp] theorem DataNU.toN_dd (c : DataNU) (R : Roots) : (c.toN R).dd = c.dd := rfl
theorem DataNU.toN_γd (c : DataNU) (R : Roots) : (c.toN R).γd = c.γsd := rfl


/-- **The abstract state a crash leaves** (I-B, I-F): nothing pending, the backend `X`, the images and the rename kept. -/
def DA.crashTo [GooseExts] (d : DA) (X : Option backend.Data) : DA := { d with db := X, pend := none }

theorem DA.crashTo_db [GooseExts] (d : DA) (X : Option backend.Data) : (d.crashTo X).db = X := rfl

theorem dataCrashC_crashTo [GooseExts] {d : DA} {X : Option backend.Data} (hok : dataAbsOkU d)
    (hX : ∀ D, X = some D → bootStageB D ∨ d.dbOut D) :
    dataCrashC d (d.crashTo X) ∧ (d.crashTo X).pend = none := by
  refine ⟨⟨rfl, hok.2.2, fun D hD => ?_⟩, rfl⟩
  rcases hD with h | h
  · exact hX D h
  · cases h

/-- **The snapshot directory a tree names `member/snap` under a root `dd` is what its path resolves to** (the converse of
`Robust.lookupH_snap_dir`). -/
theorem lookupH_snap_of {R : Roots} {V : Hist} {dd : GoString} {jd jm J : Ino} (hR : RootsOk R) (hrd : (dd, jd) ∈ R)
    (h1 : V.now.entry jd go!"member" = some (.dir jm)) (h2 : V.now.entry jm go!"snap" = some (.dir J)) :
    lookupH R V (joinPath dd [go!"member", go!"snap"]) = some (.dir J) := by
  have hok : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold NameOk; decide
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold NameOk; decide
    · cases hx
  unfold lookupH
  rw [lookup_joinPath (st := Hist.st R V) hR hrd hok, histSt_tree]
  simp only [walk, h1, h2]

/-- A crash keeping `K` of a claim logged with `e` at `x`: the name `b` as before, unless `e` is kept and writes it. -/
theorem valAfter_log_skipU (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Fs.Ents) (hn : ¬ (K x ∧ e.op.Writes j b)) :
    (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [ite_eq_right (by simpa using hn), List.append_nil]

theorem valAfter_log_lastU (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Fs.Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [ite_eq_left (by simp [hK, hw])]
  simp

section handlesR
open Perennial.EtcdGrove.Robust
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The snapshot directory's slot at its pin gives its handle. -/
theorem pinSlotU_read (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName) :
    pinSlot g.γps (snapHandleU c img g) ∗ dataPin g.γps γk ⊢
      pinSlot g.γps (snapHandleU c img g) ∗ snapHandleU c img g γk := by
  iintro ⟨Hps, #Hpin⟩
  iunfold pinSlot at Hps
  icases Hps with (Hn | ⟨%x, #Hpx, #Hsx⟩)
  · iexfalso
    iunfold dataPin at Hpin
    iunfold dataPinNone at Hn
    icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hn with %h
    cases h
  · iunfold dataPin at Hpin Hpx
    icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hpx with %h
    obtain rfl := Option.some.inj h
    isplitl []
    · iunfold pinSlot; iright; iexists γk; iunfold dataPin; iframe Hpx Hsx
    iexact Hsx

/-- **The snapshot directory's handle, read from the registry** (a later credit). -/
theorem dataHU_snap (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName) :
    ⊢ £ 1 -∗ dataHU c img g -∗ dataPin g.γps γk ={⊤}=∗ snapHandleU c img g γk := by
  iintro Hc #HH #Hpin
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, #Hreg, -, -⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHBU at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hps, #Hsh⟩ := pinSlotU_read c img g γk $$ [Hps]
  · iframe Hps Hpin
  imod Hclose $$ [Hps Hpr Hpk] with -
  · inext; iunfold dataHBU; iframe Hps Hpr Hpk
  imodintro; iexact Hsh

/-- **The snapshot directory's handle and a crash-mode open's record, read in one opening** (a later credit). -/
theorem dataHU_snapRec (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName)
    (y : Ino × backend.Data × GName × DataO) :
    ⊢ £ 1 -∗ dataHU c img g -∗ dataPin g.γps γk -∗ dataPinK g.γpr y ={⊤}=∗
      snapHandleU c img g γk ∗ recHandleU y := by
  iintro Hc #HH #Hpin #Hpy
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, #Hreg, -, -⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHBU at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hps, #Hsh⟩ := pinSlotU_read c img g γk $$ [Hps]
  · iframe Hps Hpin
  ihave ⟨Hpr, #Hx⟩ := dataReg_lookup g.γpr recHandleU y $$ [Hpr]
  · iframe Hpr Hpy
  imod Hclose $$ [Hps Hpr Hpk] with -
  · inext; iunfold dataHBU; iframe Hps Hpr Hpk
  imodintro; iframe Hsh Hx

/-- **The snapshot directory's handle and a backend's commit invariant, read in one opening** (a later credit). -/
theorem dataHU_snapBk (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName)
    (y : GName × Ino × DataO) :
    ⊢ £ 1 -∗ dataHU c img g -∗ dataPin g.γps γk -∗ dataPinK g.γpk y ={⊤}=∗
      snapHandleU c img g γk ∗ bkHandleU y := by
  iintro Hc #HH #Hpin #Hpy
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, #Hreg, -, -⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHBU at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hps, #Hsh⟩ := pinSlotU_read c img g γk $$ [Hps]
  · iframe Hps Hpin
  ihave ⟨Hpk, #Hx⟩ := dataReg_lookup g.γpk bkHandleU y $$ [Hpk]
  · iframe Hpk Hpy
  imod Hclose $$ [Hps Hpr Hpk] with -
  · inext; iunfold dataHBU; iframe Hps Hpr Hpk
  imodintro; iframe Hsh Hx

end handlesR

section crashArms
open Perennial.EtcdGrove.Robust
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]


/-- **The snapshot directory across the crash, from its handle** (I-S): the invariant opened with a later credit and
crossed raw (`snapDir_crashRaw_at`), at the images `img`; the body's half of the removal counter's authority at 0
refutes every removal fact (`snapRmM`: no `.snap.db` is removed before Start, `server.go:1123, :2164`). -/
theorem dataSnapU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName) (js : Ino)
    (nec : FsNoErrAll) (hV2 : V'.2 = []) (hlkJ : lookupH g.R V' (config.snapDirOf c.dd) = some (.dir js))
    (hDs : ∀ x ∈ Dx, ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x))
    (hDt : ∀ x ∈ Dx, V'.now.entry js go!".touch" ≠ some (.file x)) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      snapHandleU (hG := ⟨G, atCtxD L⟩) c img g γk -∗ token (GF := GF) γk -∗
      monoNatAuthOwn (GF := GF) g.γrm (1 : Qp).half 0 -∗
      dataKeptW L (c.toN g.R) V' -∗ osSharedInv (L := atCtxD L) g.R -∗
      snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) g.R (config.snapDirOf c.dd) js V' -∗
      ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) g.R (config.snapDirOf c.dd) js V' i) -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D4 : List Ino, snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) g.R (config.snapDirOf c.dd) c.γsd img
          (fun _ : w64 => iprop(False)) ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V' := by
  have hcx := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hc #Hcr #Hsh Htok Ha Hkept #Hsi Hraw Hslots Hr
  ihave Hkeep : iprop(snapDirKeep (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γsd img
      (snapRmM (hG := ⟨G, atCtxD L⟩) g.γrm)) $$ [Htok]
  · iunfold snapHandleU at Hsh
    icases Hsh with ⟨%γl, %γh, #Hinv⟩
    iunfold snapDirKeep
    iexists γk, γl, γh
    iframe Hinv Htok
  iunfold dataKeptW at Hkept
  isimp only [DataNU.toN_R, DataNU.toN_dd] at Hkept
  imod snapCrash.snapDir_crashRaw_at (nec := nec) Q (atCtxD L) (atCtxD L') Dx tt V' hV2 g.R js
      (config.snapDirOf c.dd) c.γsd img img (snapRmM (hG := ⟨G, atCtxD L⟩) g.γrm) (fun _ => iprop(False)) none
      hlkJ hDs hDt
      $$ Hc Hkeep Hcr [Ha] [] Hkept Hsi Hr Hraw Hslots [] with ⟨%D4, Hraw', Hr⟩
  · iintro %S #HA
    by_cases hS : ∃ i, S i
    · obtain ⟨i, hi⟩ := hS
      ihave Hlb := HA $$ %i %hi
      iunfold snapRmM at Hlb
      icases monoNatLbOwn_valid g.γrm _ _ _ $$ Ha Hlb with %h
      iexfalso; ipureintro; omega
    · iintro !> %j %hj
      iexfalso; ipureintro; exact hS ⟨j, hj.1⟩
  · iintro !> %j %Dt H; iexact H
  · unfold snapCrash.reviveG; iempintro
  imodintro
  iexists D4
  iframe Hraw' Hr

/-- **The spine arm at `L'`, assembled at the crashed tree** (`dataIdleU`'s arm 3): from `member` at `jm` and
`member/snap` at `js` in the crashed tree, the probes' kinds there, the new generation's whole claims under the data
root and the snapshot directory's rights, and the caller's crash of the `db` row and of the snapshot directory (`HW`,
given the directory's raw rights and the files taken so far, none in `js`). -/
theorem dataIdleU_made (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF)
    (Φ : Option backend.Data → Prop) (jd jm js : Ino) (blank : Bool) (P : IProp GF)
    (hrd : (c.dd, jd) ∈ c.R) (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (h1 : V'.now.entry jd go!"member" = some (.dir jm)) (h2 : V'.now.entry jm go!"snap" = some (.dir js))
    (htd : touchP (V'.now.entry jd)) (htm : touchP (V'.now.entry jm))
    (hJs : ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSharedInv (L := atCtxD L') c.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      dataSnapOwnJ L' c -∗
      (∀ Dx : List Ino, ⌜∀ x ∈ Dx, ∀ b, V'.now.entry js b ≠ some (.file x)⌝ -∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
        snapCrash.dirOwnRawR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' -∗
        ([∗list] i ∈ snap.allW64, snapCrash.slotR (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) js V' i) ={⊤}=∗
        ∃ (D4 : List Ino) (o : Option backend.Data), ⌜Φ o⌝ ∗
          dataSnapDbIdle L' (namesOf V' js (.only [go!"db"])) blank o ∗
          snapCrash.snapDirRaw (hG := ⟨G, atCtxD L'⟩) c.R (config.snapDirOf c.dd) c.γd img
            (fun _ : w64 => iprop(False)) ∗ P ∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D4 ++ Dx) tt V') ={⊤}=∗
      ∃ (D' : List Ino) (o : Option backend.Data), ⌜Φ o⌝ ∗ dataIdleU L' c img o ∗ P ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hsi' HJs Hown HW
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl h1
  have tDJ : WalFs.TDesc V'.now jd js := .step jm _ js tDm h2
  obtain ⟨-, -, -, hdm, hdJ, hmJ⟩ := memberCrash.spineDirs hw hrd h1 h2
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [go!"member"]))
    (Robust.namesOf_cur_mem V' jd _ _ touch_mem_exceptMember) htd (fun i hi => hD i hi jd _ .refl) $$ Hr
    with ⟨%D1, %hD1, Ht1, Hr⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except [go!"snap"]))
    (Robust.namesOf_cur_mem V' jm _ _ touch_mem_exceptSnap) htm (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hdm)
      · exact hD i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  have hDjs : ∀ x ∈ D2 ++ (D1 ++ D), ∀ b, V'.now.entry js b ≠ some (.file x) := by
    intro x hx b
    rcases List.mem_append.1 hx with h | h
    · exact file_ne_of_ne hw (hD2 x h) (.inl hmJ)
    rcases List.mem_append.1 h with h | h
    · exact file_ne_of_ne hw (hD1 x h) (.inl hdJ)
    · exact hD x h js b tDJ
  have hjd : jd ∈ Js := hJs jd .refl
  have hjm' : jm ∈ Js := hJs jm tDm
  have hjJ : js ∈ Js := hJs js tDJ
  icases bigSepL_take hjd $$ HJs with ⟨Hjd, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hdm)).2 hjm') $$ HJs with ⟨Hjm, HJs⟩
  icases bigSepL_take ((List.mem_erase_of_ne (Ne.symm hmJ)).2 ((List.mem_erase_of_ne (Ne.symm hdJ)).2 hjJ)) $$ HJs
    with ⟨HJ, -⟩
  imod dataSnapOpenU L' c V' hV2 jd jm js hrd h1 h2 hsd hfit nec $$ Hsi' Hjd Hjm Hown HJ
    with ⟨Hjd', Hjm', #Hsp', #Hsm', Hdo, Hslots, HdbN, Hcall'⟩
  imod HW $$ %(D2 ++ (D1 ++ D)) %hDjs Hr Hdo Hslots with ⟨%D4, %o, %hΦ, Hdbi', Hna', HP, Hr⟩
  imodintro
  iexists D4 ++ D2 ++ D1, o
  simp only [List.append_assoc]
  isplitr; · ipureintro; exact hΦ
  iframe Hr Hsp' HP
  iunfold dataIdleU
  iexists jd, (⟨(∅ : Ents).insert go!"member" (.dir jm), [], (∅ : Ents).insert go!"member" (.dir jm)⟩ : NamesH), blank
  isplitr
  · ipureintro; exact ⟨hrd, namesSettled_of_nil _ _ rfl rfl⟩
  isplitr
  · ipureintro; intro b hb
    by_cases e : b = go!"member"
    · subst e; simp
    · simp [e] at hb; exact absurd hb.symm e
  isplitr
  · iunfold touchLeft; ileft; ipureintro; simp
  iright
  iexists jm, (⟨(∅ : Ents).insert go!"snap" (.dir js), [], (∅ : Ents).insert go!"snap" (.dir js)⟩ : NamesH)
  isplitr
  · ipureintro; exact ⟨by simp, namesSettled_of_nil _ _ rfl rfl⟩
  iunfold dataMemberIdleU
  isplitr
  · ipureintro; intro b hb
    by_cases e : b = go!"snap"
    · subst e; simp
    · simp [e] at hb; exact absurd hb.symm e
  isplitr
  · iunfold touchLeft; ileft; ipureintro; simp
  iright
  iexists js, namesOf V' js (.only [go!"db"])
  isplitr
  · ipureintro; exact ⟨by simp, namesOf_nil_settled V' hV2 js _⟩
  isplitl [Hjd' Hjm' Ht1 Ht2]
  · iexists namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"])
    isplitr; · ipureintro; exact ⟨namesOf_nil_settled V' hV2 jd _, namesOf_nil_settled V' hV2 jm _⟩
    iframe Hsm' Hjd' Ht1 Hjm' Ht2
  iframe Hsp' Hcall' HdbN Hdbi' Hna'

/-- **The rows at `L'` without `member/snap`** (`dataIdleU`'s arms 1-2, at `blank = false`): the data directory at the
crashed tree (its names only `.touch` and `member`, the probe absent or a file), `member` absent or a directory without
`snap` (its names only `.touch` and `snap`), the new generation's whole claims, and the snapshot map's authority. -/
theorem dataIdleU_noSnap (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (Js : List Ino) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (o : Option backend.Data)
    (jd : Ino) (hrd : (c.dd, jd) ∈ c.R) (hV2 : V'.2 = []) (hw : TreeWf c.R V'.now)
    (hn1 : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) (htd : touchP (V'.now.entry jd))
    (hJs : ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) (ho : o.getD ∅ = ∅)
    (hm : V'.now.entry jd go!"member" = none ∨ ∃ jm, V'.now.entry jd go!"member" = some (.dir jm) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) ∧ touchP (V'.now.entry jm) ∧
      V'.now.entry jm go!"snap" = none) :
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) ={⊤}=∗
      ∃ D' : List Ino, dataIdleU L' c img o ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (D' ++ D) tt V' := by
  iintro Hr HJs Ha
  icases bigSepL_take (hJs jd .refl) $$ HJs with ⟨Hjd, HJs⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') D tt V' jd (namesOf V' jd (.except [])) (Robust.namesOf_except_cur' V' jd _)
    htd (fun i hi => hD i hi jd _ .refl) $$ Hr with ⟨%D1, %hD1, Ht1, Hr⟩
  have hnI : namesIn (namesOf V' jd (.except [])) [go!".touch", go!"member"] := by
    intro b hb; rw [Robust.namesOf_except_cur'] at hb; exact hn1 b hb
  rcases hm with hm0 | ⟨jm, hem, hn2, htm, hs0⟩
  · imodintro
    iexists D1
    iframe Hr
    iunfold dataIdleU
    iexists jd, namesOf V' jd (.except []), false
    isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
    isplitr; · ipureintro; exact hnI
    iframe Ht1
    ileft; iframe Hjd Ha; ipureintro; exact ⟨by rw [Robust.namesOf_except_cur']; exact hm0, rfl, ho⟩
  have hjmd : jm ≠ jd := named_ne_root hw hrd hem
  have tDm : WalFs.TDesc V'.now jd jm := .step jd _ jm .refl hem
  icases bigSepL_take ((List.mem_erase_of_ne hjmd).2 (hJs jm tDm)) $$ HJs with ⟨Hjm, -⟩
  icases touch_crash Q (atCtxD L) (atCtxD L') (D1 ++ D) tt V' jm (namesOf V' jm (.except []))
    (Robust.namesOf_except_cur' V' jm _) htm (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact file_ne_of_ne hw (hD1 i h) (.inl hjmd.symm)
      · exact hD i h jm _ tDm) $$ Hr with ⟨%D2, %hD2, Ht2, Hr⟩
  imodintro
  iexists D2 ++ D1
  rw [List.append_assoc]
  iframe Hr
  iunfold dataIdleU
  iexists jd, namesOf V' jd (.except []), false
  isplitr; · ipureintro; exact ⟨hrd, namesOf_nil_settled V' hV2 jd _⟩
  isplitr; · ipureintro; exact hnI
  iframe Ht1
  iright; iexists jm, namesOf V' jm (.except [])
  isplitr; · ipureintro; exact ⟨by rw [Robust.namesOf_except_cur']; exact hem, namesOf_nil_settled V' hV2 jm _⟩
  iunfold dataMemberIdleU
  isplitr; · ipureintro; intro b hb; rw [Robust.namesOf_except_cur'] at hb; exact hn2 b hb
  iframe Ht2
  ileft; iframe Hjd Hjm Ha; ipureintro; exact ⟨by rw [Robust.namesOf_except_cur']; exact hs0, rfl, ho⟩


/-- **The open backend's crash from its commit invariant** (I-B, I-F; `Robust.dataBk_crash` at the boot-stage payload
`KBu`): the invariant opened with the body's later credit and closed on its crashed side with the token; every side of
its body (running, stopped with the record, closed with the durable file `Close` left) leaves the file at the durable
data or the pending commit's, both boot stages (`KBu`). -/
theorem dataBkU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (γt : GName) (i0 J : Ino) (o : DataO)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗ bkHandleU (hG := ⟨G, atCtxD L⟩) (γt, i0, o) -∗
      token (GF := GF) γt -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D' : backend.Data, ⌜bootStageB D'⌝ ∗ bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hlc #Hcr #Hbk Htok Hr
  iunfold bkHandleU at Hbk
  icases Hbk with ⟨%γb, %P, %W, %Pk, %IC, %Out, %gic, %gout, #Hinv⟩
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : backend.Data, dbCrashKeep γb.db i0 Dl Dn ∗ KBu (GF := GF) Dl Dn) ∨
      (∃ Dl Dn : backend.Data, dbFileDurC i0 Dn ∗ KBu (GF := GF) Dl Dn))) $$ [Htok Hlc]
  · iunfold cmtInvKc at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, -, #Hinv⟩
    iinv Hinv with Hb Hclose
    imod lc_fupd_elim_later $$ Hlc Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    iunfold cmtBodyK at Hb
    icases Hb with (⟨%Dc, %Dl, Hrec, HK, -, -, -⟩ | ⟨-, (⟨%Dl, %Dn, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe Hrec HK
    · imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe Hrec HK
    · imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe Hfd HK
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  imod Hbody with Hbody
  icases Hbody with (⟨%Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · iunfold KBu at HK
    icases HK with %hK
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γb.db i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    ipureintro
    rcases hD' with rfl | rfl
    · exact hK.1
    · exact hK.2
  · iunfold KBu at HK
    icases HK with %hK
    isimp only [dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact hK.2
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf'

/-- **The crash-mode open's record across the crash** (I-B, I-F; `Robust.dataRec_crash` at `KBu`): the record and the
body's token make `bkRecTok`, whose crash law (the body's two credits) leaves bbolt's crash record or the durable file
the crash-mode `Close` left, at a boot stage. -/
theorem dataRecU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (i0 J : Ino) (Dd : backend.Data) (γo : GName) (o : DataO)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      recHandleU (hG := ⟨G, atCtxD L⟩) (i0, Dd, γo, o) -∗ token (GF := GF) γo -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D' : backend.Data, ⌜bootStageB D'⌝ ∗ bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hl1 Hl2 #Hcr #Hrh Htok Hr
  iunfold recHandleU at Hrh
  icases Hrh with ⟨%KB, %IC, %Out, %gic, %gout, %P, %W, %Pk, %hKB, #Hra⟩
  subst hKB
  imod backend.bkRecTok_crash i0 Dd KBu γo $$ [Htok Hl1 Hl2] with Hbody
  · iframe Hcr Hl1 Hl2
    iunfold backend.bkRecTok
    iexists IC, Out, gic, gout, P, W, Pk
    iframe Hra Htok
  icases Hbody with (⟨%γd, %Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · iunfold KBu at HK
    icases HK with %hK
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γd i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    ipureintro
    rcases hD' with rfl | rfl
    · exact hK.1
    · exact hK.2
  · iunfold KBu at HK
    icases HK with %hK
    isimp only [dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurC_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact hK.2
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf'

/-- **The durable spine keeps the snapshot directory once** (`dataKeptW` from `osSpineDur`): the crashed tree resolves
the snapshot directory's path to the spine's end, and every path of the old generation to it names that directory. -/
theorem dataKeptW_of_spine (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (c : Robust.DataN) (jd J : Ino) (hRok : RootsOk c.R) (hrd : (c.dd, jd) ∈ c.R)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"]) :
    ⊢ osSharedInv (L := atCtxD L) c.R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' -∗
      osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] J ={⊤}=∗
      ⌜lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J)⌝ ∗ dataKeptW L c V' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D tt V' := by
  iintro #Hsi Hr #Hsp
  ihave #Hpd : osPathDur (hG := ⟨G, atCtxD L⟩) c.R (config.snapDirOf c.dd) J $$ []
  · iunfold osPathDur
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hrd, ?_, hsd⟩
      intro c' hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact memberCrash.nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hsp
  imod memberCrash.osPathDur_lookup Q (atCtxD L) (atCtxD L') D tt V' c.R ⊤ (by simp) _ J $$ Hsi Hr Hpd
    with ⟨%hJ, Hr⟩
  ihave #Hkr := memberCrash.snapDirKeptR_of (atCtxD L) c.R V' _ J hJ $$ Hpd
  imodintro
  iframe Hr
  isplitr; · ipureintro; exact hJ
  iunfold dataKeptW
  iintro %dq %j Hp
  iunfold memberCrash.snapDirKeptR at Hkr
  ihave %h := Hkr $$ Hp
  imodintro; iframe Hp; ipureintro; exact h

/-- **`moved` across the crash** (row D6; `Robust.dataBody_crash_moved` without the overlay): the durable spine, the
directories' claims (their probes), the name `db` durably naming the backend file, the commit invariant's crash
(`dataBkU_crash`: a boot stage) and the snapshot directory's (`dataSnapU_crash`), from the registry read once. -/
theorem dataMovedU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))
    (hok : dataAbsOkU d) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 1 -∗ £ 1 -∗
      dataHU c img g -∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 -∗ dataBodyU c img g d .moved ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hc1 Hc2 #HH Ha Hb
  isimp only [dataBodyU] at Hb
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %hdbt, Hdirs, #Hsp, Hdn, Hbo, -, Hsnaps⟩
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH⟩ := hdirs
  have hrd : (c.dd, jd) ∈ g.R := hrd
  ihave #Hsi : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
  · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  -- the spine `member/snap`, durable
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D true V' g.R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jmw, h1, h2⟩ := walk_two hwk
  -- the directories' claims
  ihave Hcl := dataClM_claims (atCtxD L) jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D true V' g.R (dataClM jd cd ms) n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (fun x hx => by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClM, hx]) hK3
  have hKd : ∀ h ∈ cd.hs, ∀ y e E, (y, e, E) ∈ h.ents → (K y ↔ (K y ∨ y < n)) := by
    intro h hh y e E hy
    refine ⟨Or.inl, fun h' => h'.elim id (fun hlt => ?_)⟩
    rw [← dirClL_hs jd cd] at hh
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hh
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hc0
    exact hK2 _ (List.mem_map.2 ⟨x0, by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClM, hx0], rfl⟩) y e E hy hlt
  have hP := hH (fun y => K y ∨ y < n) (fun _ _ _ _ _ _ hlt => Or.inr hlt)
  have eD' : ∀ b, V'.now.entry jd b = cd.val jd (fun y => K y ∨ y < n) b :=
    fun b => (eD b).trans (dirCl_val_congrK cd hKd b)
  obtain ⟨-, ht1, hm1⟩ := hP
  rcases hm1 with ⟨hmn, -⟩ | ⟨jm, cm, ss, rfl, hmem, -, ht2, hs2⟩
  · rw [← eD', h1] at hmn; cases hmn
  have h1' : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD']; exact hmem
  have hjw : jmw = jm := by rw [h1] at h1'; cases h1'; rfl
  rw [hjw] at h2
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (fun x hx => by simp [dataClM, hx]) hK3
  have hKm : ∀ h ∈ cm.hs, ∀ y e E, (y, e, E) ∈ h.ents → (K y ↔ (K y ∨ y < n)) := by
    intro h hh y e E hy
    refine ⟨Or.inl, fun h' => h'.elim id (fun hlt => ?_)⟩
    rw [← dirClL_hs jm cm] at hh
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hh
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hc0
    exact hK2 _ (List.mem_map.2 ⟨x0, by simp [dataClM, hx0], rfl⟩) y e E hy hlt
  have eM' : ∀ b, V'.now.entry jm b = cm.val jm (fun y => K y ∨ y < n) b :=
    fun b => (eM b).trans (dirCl_val_congrK cm hKm b)
  have htd : touchP (V'.now.entry jd) := by unfold touchP; rw [eD']; exact ht1
  have htm : touchP (V'.now.entry jm) := by unfold touchP; rw [eM']; exact ht2
  -- the name `db` and the backend file
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, -⟩
  iunfold dataDbName at Hdn
  icases Hdn with ⟨-, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') D true V' g.R J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed i0) ⊤ (by simp) $$ Hsi Hr Hn Hnc with ⟨%hdb, Hr, -⟩
  unfold durNamed at hdb
  -- the registry, read once: the snapshot directory's handle and the commit invariant
  isimp only [dataSnapsB, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hpin, Htk⟩
  iunfold dataBkOpen at Hbo
  icases Hbo with ⟨%γt, #Hpk, Htok, Hlc⟩
  imod dataHU_snapBk c img g γk (γt, i0, g.toG.o) $$ Hc1 HH Hpin Hpk with ⟨#Hsh, #Hbk⟩
  -- the snapshot directory kept by the spine
  have hks := dataKeptW_of_spine (G := G) Q L L' D true V' (c.toN g.R) jd J hRok hrd hsd
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hks
  imod hks $$ Hsi Hr Hsp with ⟨%hlkJ, Hkept, Hr⟩
  have hk : callKey g.R (config.snapDirOf c.dd) = callKey g.R c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : dataSnapOwnJ L' (c.toN g.R) $$ [Hcp]
  · iunfold dataSnapOwnJ; iframe Hos; rw [DataNU.toN_R, DataNU.toN_dd, hk]; iexact Hcp
  have hmd := dataIdleU_made (G := G) Q L L' D true V' Js (c.toN g.R) img
    (fun o => ∃ Db, o = some Db ∧ bootStageB Db) jd jm J true iprop(emp) hrd hfs hV2 hw h1' h2 htd htm
    (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
  imod hmd $$ Hr Hsi' HJs Hown [Hlc Htok Hc2 Ha Hkept Htk]
    with ⟨%D', %o, %hΦ, Hidle, -, #Hsp', Hr⟩
  · iintro %Dx %hDx Hr Hdo Hslots
    have hi0 : i0 ∉ Dx := fun hm => hDx i0 hm go!"db" hdb
    imod dataBkU_crash Q L L' Dx true V' γt i0 J g.toG.o hQ nec hdb hi0 $$ Hlc Hcr Hbk Htok Hr
      with ⟨%Db, %hb, Hfile, Hr⟩
    have hDs : ∀ x ∈ i0 :: Dx, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
      intro x hx i
      rcases List.mem_cons.1 hx with rfl | hx
      · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
      · exact hDx x hx _
    have hDt : ∀ x ∈ i0 :: Dx, V'.now.entry J go!".touch" ≠ some (.file x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact file_ne_of_ne hw hdb (.inr (by decide))
      · exact hDx x hx _
    imod dataSnapU_crash Q L L' (i0 :: Dx) true V' c img g γk J nec hV2 hlkJ hDs hDt
      $$ Hc2 Hcr Hsh Htk Ha Hkept Hsi Hdo Hslots Hr with ⟨%D4, Hraw, Hr⟩
    imodintro
    iexists D4 ++ [i0], some Db
    isplitr; · ipureintro; exact ⟨Db, rfl, hb⟩
    isplitl [Hfile]
    · unfold dataSnapDbIdle; iright; iexists i0
      isplitr; · ipureintro; rw [namesOf_cur_mem V' J _ _ (by simp [NameSet.Mem])]; exact hdb
      simp only [Option.getD_some]
      unfold bbolt.fileHoldsMDurCI
      icases Hfile with (Hf | ⟨%h0, Hf⟩)
      · iright; unfold dataDbLeftAt; iright
        isplitr; · ipureintro; rfl
        iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L'⟩) i0 Db $$ Hf
      · ileft; iframe Hf; ipureintro; exact h0
    isplitl [Hraw]; · iexact Hraw
    isplitr; · iempintro
    rw [show D4 ++ [i0] ++ Dx = D4 ++ i0 :: Dx by simp]; iexact Hr
  obtain ⟨Db, rfl, hb⟩ := hΦ
  imodintro
  iexists d.crashTo (some Db)
  isplitr
  · ipureintro; exact dataCrashC_crashTo hok (fun D0 h => .inl (by cases h; exact hb))
  isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
  iright; iexists jd, J; iframe Hsp'; ipureintro; exact hrd


/-- **`opened` across the crash** (row D6; `Robust.dataBody_crash_opened` without the overlay): route (A)'s claims
(`member` and `member/snap` kept, the made rows' `dataMkDur`); the pending name `db` lost (no backend) or naming the
record's file, whose crash (`dataRecU_crash`, the body's two credits) leaves a boot stage; the snapshot directory from
its handle, read with the record's in one opening. -/
theorem dataOpenedU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))
    (hok : dataAbsOkU d) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 1 -∗ £ 1 -∗
      dataHU c img g -∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 -∗ dataBodyU c img g d .opened ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hc1 Hc2 #HH Ha Hb
  isimp only [dataBodyU] at Hb
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %htie, Hdirs, Hop, Hsnaps⟩
  obtain ⟨hdbt, hgone, hmk⟩ := htie
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH⟩ := hdirs
  have hrd : (c.dd, jd) ∈ g.R := hrd
  ihave #Hsi : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
  · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  ihave Hcl := dataClA_claims (atCtxD L) jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D true V' g.R (dataClA jd cd ms) n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, Hcl⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have hKc : ∀ cc ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ cc.ents → y < n → K y := fun cc hc y x X hy hlt => by
    rw [← dataClA_hs jd cd ms] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact hK2 c0 hc0 y x X hy hlt
  have hP := hH K hKc
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (fun x hx => by
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClA, hx]) hK3
  obtain ⟨-, ht1, hm1⟩ := hP
  rcases hm1 with ⟨hmn, -⟩ | ⟨jm, cm, ss, rfl, hmem, -, ht2, hs2⟩
  · icases dataDbOpened_made L (c.toN g.R) g.toG _ n i0 Dd $$ Hop with ⟨%hsm, -⟩
    exfalso
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · cases hsm
    · cases hsm
    · have h := (hmk K hKc jm cm js hs rfl).1; rw [hmn] at h; cases h
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hmem
  have hjm : jm ≠ jd := named_ne_root hw hrd hem
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (fun x hx => by
      rcases ss with _ | ⟨js, hs⟩ <;> simp [dataClA, hx]) hK3
  rcases hs2 with ⟨hsn0, -⟩ | ⟨js, hs, rfl, hsnap, -⟩
  · icases dataDbOpened_made L (c.toN g.R) g.toG _ n i0 Dd $$ Hop with ⟨%hsm, -⟩
    exfalso
    rcases ss with _ | ⟨js, hs⟩
    · cases hsm
    · have h := (hmk K hKc jm cm js hs rfl).2; rw [hsn0] at h; cases h
  have hes : V'.now.entry jm go!"snap" = some (.dir js) := by rw [eM]; exact hsnap
  have htd : touchP (V'.now.entry jd) := by unfold touchP; rw [eD]; exact ht1
  have htm : touchP (V'.now.entry jm) := by unfold touchP; rw [eM]; exact ht2
  have hjsc : (js, NameSet.only [go!"db"], hs) ∈ (dataClA jd cd (some (jm, cm, some (js, hs)))).map (·.1) := by
    simp [dataClA]
  have eS : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
    hK3 _ hjsc go!"db" (by simp [NameSet.Mem])
  have hKs : ∀ y x X, (y, x, X) ∈ hs.ents → y < n → K y := fun y x X hy hlt => hK2 _ hjsc y x X hy hlt
  have hlkJ : lookupH g.R V' (config.snapDirOf c.dd) = some (.dir js) := by
    rw [hsd]; exact lookupH_snap_of hRok hrd hem hes
  -- the opened `db`: the name pending at the record's inode
  isimp only [dataDbOpened] at Hop
  icases Hop with ⟨%hop, %γo, #Hpin, Htok, Hl1, Hl2, -⟩
  have hpn := hop.2 K hKs
  -- the registry, read once: the snapshot directory's handle and the record
  isimp only [dataSnapsB, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hps, Htk⟩
  imod dataHU_snapRec c img g γk (i0, Dd, γo, g.toG.o) $$ Hc1 HH Hps Hpin with ⟨#Hsh, #Hrh⟩
  -- the keep, from the claims
  have hko := dataKeptOnce (G := G) L (c.toN g.R) V' jd jm js cd cm (dataClA jd cd (some (jm, cm, some (js, hs))))
    (fun x hx => by simp only [dataClA]; exact List.mem_append_left _ hx) hrd hsd (dataLeftHA_all hH) hlkJ
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hko
  ihave Hkept := hko $$ Hsi Hcl
  have hk : callKey g.R (config.snapDirOf c.dd) = callKey g.R c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : dataSnapOwnJ L' (c.toN g.R) $$ [Hcp]
  · iunfold dataSnapOwnJ; iframe Hos; rw [DataNU.toN_R, DataNU.toN_dd, hk]; iexact Hcp
  have hmd := dataIdleU_made (G := G) Q L L' D true V' Js (c.toN g.R) img
    (fun o => o = none ∨ ∃ Db, o = some Db ∧ bootStageB Db) jd jm js true iprop(emp) hrd hfs hV2 hw hem hes htd htm
    (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
  imod hmd $$ Hr Hsi' HJs Hown [Hl1 Hl2 Htok Hc2 Ha Hkept Htk]
    with ⟨%D', %o, %hΦ, Hidle, -, #Hsp', Hr⟩
  · iintro %Dx %hDx Hr Hdo Hslots
    have hDt0 : ∀ x ∈ Dx, V'.now.entry js go!".touch" ≠ some (.file x) := fun x hx => hDx x hx _
    have hDs0 : ∀ x ∈ Dx, ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x) := fun x hx _ => hDx x hx _
    rcases hpn with h0 | hf0
    · imod dataSnapU_crash Q L L' Dx true V' c img g γk js nec hV2 hlkJ hDs0 hDt0
        $$ Hc2 Hcr Hsh Htk Ha Hkept Hsi Hdo Hslots Hr with ⟨%D4, Hraw, Hr⟩
      imodintro
      iexists D4, none
      isplitr; · ipureintro; exact .inl rfl
      isplitr
      · unfold dataSnapDbIdle; ileft; ipureintro
        exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, rfl⟩
      isplitl [Hraw]; · iexact Hraw
      isplitr; · iempintro
      iexact Hr
    have hdb : V'.now.entry js go!"db" = some (.file i0) := by rw [eS]; exact hf0
    have hi0 : i0 ∉ Dx := fun hm => hDx i0 hm go!"db" hdb
    imod dataRecU_crash Q L L' Dx true V' i0 js Dd γo g.toG.o hQ nec hdb hi0 $$ Hl1 Hl2 Hcr Hrh Htok Hr
      with ⟨%Db, %hb, Hfile, Hr⟩
    have hDs : ∀ x ∈ i0 :: Dx, ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x) := by
      intro x hx i
      rcases List.mem_cons.1 hx with rfl | hx
      · exact file_ne_of_ne hw hdb (.inr (snapDBName_ne_db i).symm)
      · exact hDx x hx _
    have hDt : ∀ x ∈ i0 :: Dx, V'.now.entry js go!".touch" ≠ some (.file x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact file_ne_of_ne hw hdb (.inr (by decide))
      · exact hDx x hx _
    imod dataSnapU_crash Q L L' (i0 :: Dx) true V' c img g γk js nec hV2 hlkJ hDs hDt
      $$ Hc2 Hcr Hsh Htk Ha Hkept Hsi Hdo Hslots Hr with ⟨%D4, Hraw, Hr⟩
    imodintro
    iexists D4 ++ [i0], some Db
    isplitr; · ipureintro; exact .inr ⟨Db, rfl, hb⟩
    isplitl [Hfile]
    · unfold dataSnapDbIdle; iright; iexists i0
      isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hdb
      simp only [Option.getD_some]
      unfold bbolt.fileHoldsMDurCI
      icases Hfile with (Hf | ⟨%h0, Hf⟩)
      · iright; unfold dataDbLeftAt; iright
        isplitr; · ipureintro; rfl
        iapply bbolt.fileHoldsMDurC_S (hG := ⟨G, atCtxD L'⟩) i0 Db $$ Hf
      · ileft; iframe Hf; ipureintro; exact h0
    isplitl [Hraw]; · iexact Hraw
    isplitr; · iempintro
    rw [show D4 ++ [i0] ++ Dx = D4 ++ i0 :: Dx by simp]; iexact Hr
  imodintro
  iexists d.crashTo o
  isplitr
  · ipureintro
    refine dataCrashC_crashTo hok (fun D0 h => ?_)
    rcases hΦ with rfl | ⟨Db, rfl, hb⟩
    · cases h
    · cases h; exact .inl hb
  isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
  iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd

end crashArms

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **What the crash leaves the data root** (the crash glue's `dataIn`, `WalU.lean` on `d4-m1-wal`, verbatim at
`atCtxD`): the new generation's claims on every directory under the data root (`Js`), the shared mode's invariant at
both generations, the data root's call permission, `osInv` and the dispenser above the roots at the new one, the root's
path claim there, and the crash's rest (its deleted files `D` none under the data root). -/
def dataInU (L L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (R : Roots) (dd : GoString) (V' : Hist) :
    IProp GF :=
  iprop(∃ (D Js : List Ino), ⌜V'.2 = [] ∧ TreeWf R V'.now ∧
      (∀ jd, (dd, jd) ∈ R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js) ∧
      (∀ jd, (dd, jd) ∈ R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))⌝ ∗
    crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' ∗
    osSharedInv (L := atCtxD L) R ∗ osSharedInv (L := atCtxD L') R ∗
    osCallPerm (L := atCtxD L') (callKey R dd) 1 ∗ osInv (L := atCtxD L') ∗ osAboveInv (L := atCtxD L') ∗
    (∃ jd, ⌜(dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R dd (DFrac.own 1) jd) ∗
    [∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except [])))

/-- **The data root's rights at `L'`** (`dataRootU`), from the glue's (`dataInU`'s) and the rest crash's (the root's
call permission back, or the durable spine at the root). -/
theorem dataRootU_of (L' : GooseLocalGS GF) (c : DataNU) (R : Roots) (hR : RootsOk R) :
    ⊢ osInv (L := atCtxD L') -∗ osAboveInv (L := atCtxD L') -∗ osSharedInv (L := atCtxD L') R -∗
      (∃ jd, ⌜(c.dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R c.dd (DFrac.own 1) jd) -∗
      (osCallPerm (L := atCtxD L') (callKey R c.dd) 1 ∨
        ∃ jd js : Ino, ⌜(c.dd, jd) ∈ R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) -∗
      dataRootU c L' R := by
  iintro #Hos #Hab #Hsi ⟨%jd, %hrd, Hp⟩ Hcs
  iunfold dataRootU
  iframe Hos Hab Hsi
  iexists jd
  iframe Hp
  icases Hcs with (Hc | ⟨%jd', %js, %hrd', #Hsp⟩)
  · ileft; iexact Hc
  have e := roots_root_unique R hR c.dd jd jd' hrd hrd'
  subst e
  iright; iexists js; iexact Hsp

/-- **The data directory at rest crosses a crash** (row D8, `BootRest.restTransfer`'s data part; I-B, I-F, I-N): the
rest `RestDU` of generation `L`, the crash glue's data input at the machine's roots `R` (`dataInU`; `RestDU`'s roots
are `R`, `osSharedInv` agreeing at `L`) and the request-id issue record's crash rest give the rest at `L'`, at the same
abstract state. The file system's configuration (`hfs`) and the data directory's length bound (`hdf`, `DirFits`: the
snapshot files' paths fit) are the deployment's, as `dataAllocU`'s. No later credit. -/
theorem restDU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ RestDU c img L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDU c img L' d := by
  iintro HR Hin Hic
  iunfold RestDU at HR
  icases HR with ⟨%hd, ⟨%R0, Hidle, Hroot⟩, #Hid⟩
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%D, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  ihave %hroot : iprop(⌜∃ jd, (c.dd, jd) ∈ R0⌝) $$ [Hpath]
  · icases Hpath with ⟨%jd, %hrd, -⟩; ipureintro; exact ⟨jd, hrd⟩
  obtain ⟨jd0, hrd0⟩ := hroot
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd0
  have hcr := dataIdleU_crash (GF := GF) Q L L' D true V' Js (c.toN R0) img d.db hfs hV2 hw hJs hsd
    (snap.pathFits_snapDBPath hdf) hD
  simp only [DataNU.toN_R, DataNU.toN_dd] at hcr
  imod hcr $$ Hr Hsi Hsi' HJs Hos Hcp Hidle with ⟨%D', Hidle', Hcs, -⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  imodintro
  iunfold RestDU
  isplitr; · ipureintro; exact hd
  iframe Hid'
  iexists R0
  iframe Hidle'
  iapply dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath Hcs


/-- (D6, the body's crash, by arms; WIP) **The store's representation at `d` crosses a crash** into the data directory
at rest at `L'` at an outcome `d'` of `dataCrashC`, with nothing pending, from the store's handles, half of the snapshot
removal counter's authority at 0 (refuting every removal fact of the snapshot directory's invariant) and the glue's
pieces. Arms: `first` (the dataDirs rows: `Robust.dataBody_crash_first`'s port; the spine arm `dataFirstLeftU`: the
½ claims' `touchAllU` give the probes' kinds, then `dataIdleU_crash3W` with the snapshot directory's invariant crossing
raw, `snapDir_crashRaw_at`), `opened` (`dataBody_crash_opened`: the record's crash), `moved` (`dataBody_crash_moved`:
the commit invariant's crash, `KBu` giving `bootStageB` of the backend left). -/
theorem dataRestU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 2 -∗
      dataHU c img g -∗ dataRestU c img g d ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none ∧ dataAbsOkU d⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  sorry

/-- **The data store's crash core** (row D6, `dataU.crashCore`; I-B, I-F, I-S, I-N): the store's persistent part, its
pre-handover token (which closes the store's invariant on its crashed side), the client's share of the abstract state
at `dd`, the generation's crash, the crash glue's data input at the machine's roots (`dataInU`, `walU_crashGlue`'s
`dataIn`) and the request-id issue record's crash rest give the data directory at rest at `L'` at a crash outcome `d'`
(`dataCrashC`: images kept, no rename, every backend left a boot stage or `dd`'s). Two later credits: the handles'
registry (the snapshot directory's handle) and the snapshot directory's invariant. -/
theorem dataU_crashCore (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataInvU c img γd -∗ PreDU L γd -∗ dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC dd d'⌝ ∗ RestDU c img L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hinv Hpre Hda Hlc #Hcr Hin Hic
  iunfold dataInvU at Hinv
  icases Hinv with ⟨%g, %hg, #Hs⟩
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hi, #HH, #Hid, %hne⟩
  iunfold PreDU at Hpre
  icases Hpre with ⟨%g', %hg', Htok⟩
  obtain rfl : g = g' := gnAt_agree hg hg'
  iinv Hi with Hb Hclose
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d0, Hw, Hrest⟩
  ihave %e := dataAbsU_agree γd _ _ _ _ $$ Hda Hw
  subst e
  -- the roots
  iunfold dataInU at Hin
  icases Hin with ⟨%D, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  ihave #Hsi0 : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
  · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
  imod osSharedInv_roots (L := atCtxD L) g.R ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) g.R R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
  imod dataRestU_crash Q hQ L L' D Js V' c img g dd hfs hdf hV2 hw hJs hD $$ Hr Hcr Hsi' HJs Hos Hcp Hlc HH Hrest
    with ⟨%d', ⟨%hcr, %hpend, %hok⟩, Hidle', Hcs⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  -- `RestDU`'s pure part: the store's facts on `dd` and the crash relation
  imodintro
  iexists d'
  isplitr; · ipureintro; exact hcr
  iunfold RestDU
  isplitr
  · ipureintro
    obtain ⟨hs, hr, hb⟩ := hcr
    obtain ⟨hbo, hs0, -⟩ := hok
    refine ⟨hpend, by rw [hs]; exact hs0, hr, fun D0 hD0 => ?_⟩
    rcases hb D0 (.inl hD0) with h | h
    · exact h
    · exact hbo D0 h
  iframe Hid'
  iexists g.R
  iframe Hidle'
  iapply dataRootU_of L' c g.R hRok $$ Hos Hab Hsi' Hpath Hcs
end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
