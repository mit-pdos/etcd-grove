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



/-- **The abstract state a crash leaves** (I-B, I-F): nothing pending, the backend `X`, the images and the rename kept. -/
def DA.crashTo [GooseExts] (d : DA) (X : Option backend.Data) : DA := { d with db := X, pend := none }

theorem DA.crashTo_db [GooseExts] (d : DA) (X : Option backend.Data) : (d.crashTo X).db = X := rfl

theorem dataCrashC_crashTo [GooseExts] {d : DA} {X : Option backend.Data} (hok : dataAbsOkU d)
    (hX : ∀ D, X = some D → bootStageB D ∨ d.dbOut D) :
    dataCrashC d (d.crashTo X) ∧ (d.crashTo X).pend = none := by
  refine ⟨⟨rfl, hok.2.2.1, hok.2.2.2, fun D hD => ?_⟩, rfl⟩
  rcases hD with h | h
  · exact hX D h
  · cases h

/-- (D3-16) `dataCrashC_crashTo` before `Finalize`: every backend left the frozen state does not hold is a boot stage
and a pre-`Create` image. -/
theorem dataCrashCU_crashTo [GooseExts] {d : DA} {X : Option backend.Data} (hok : dataAbsOkU d)
    (hX : ∀ D, X = some D → (bootStageB D ∧ bkPreImageU D) ∨ d.dbOut D) :
    dataCrashCU d (d.crashTo X) ∧ (d.crashTo X).pend = none := by
  refine ⟨⟨rfl, hok.2.2.1, hok.2.2.2, fun D hD => ?_⟩, rfl⟩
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
theorem valAfter_log_skipUC (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Fs.Ents) (hn : ¬ (K x ∧ e.op.Writes j b)) :
    (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [ite_eq_right (by simpa using hn), List.append_nil]

theorem valAfter_log_lastUC (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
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
      snapHandleU c img g γk ∗ recHandleU g.γpf y := by
  iintro Hc #HH #Hpin #Hpy
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, #Hreg, -, -⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHBU at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hps, #Hsh⟩ := pinSlotU_read c img g γk $$ [Hps]
  · iframe Hps Hpin
  ihave ⟨Hpr, #Hx⟩ := dataReg_lookup g.γpr (recHandleU g.γpf) y $$ [Hpr]
  · iframe Hpr Hpy
  imod Hclose $$ [Hps Hpr Hpk] with -
  · inext; iunfold dataHBU; iframe Hps Hpr Hpk
  imodintro; iframe Hsh Hx

/-- **The snapshot directory's handle and a backend's commit invariant, read in one opening** (a later credit). -/
theorem dataHU_snapBk (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName)
    (y : GName × Ino × DataO) :
    ⊢ £ 1 -∗ dataHU c img g -∗ dataPin g.γps γk -∗ dataPinK g.γpk y ={⊤}=∗
      snapHandleU c img g γk ∗ bkHandleU g.γpf y := by
  iintro Hc #HH #Hpin #Hpy
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, #Hreg, -, -⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHBU at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  ihave ⟨Hps, #Hsh⟩ := pinSlotU_read c img g γk $$ [Hps]
  · iframe Hps Hpin
  ihave ⟨Hpk, #Hx⟩ := dataReg_lookup g.γpk (bkHandleU g.γpf) y $$ [Hpk]
  · iframe Hpk Hpy
  imod Hclose $$ [Hps Hpr Hpk] with -
  · inext; iunfold dataHBU; iframe Hps Hpr Hpk
  imodintro; iframe Hsh Hx

theorem dataSnapAuthWU_auth (c : DataNU) (img : w64 → backend.Data → IProp GF) (w : Bool) (ms : DataSub)
    (h : w = false → Robust.DataSub.snapMade ms = false) :
    dataSnapAuthWU (GF := GF) c img w ms ⊢ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) := by
  cases w
  · unfold dataSnapAuthWU dataSnapAuthU
    rw [h rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .rfl
  · unfold dataSnapAuthWU; simp only [↓reduceIte]; exact .rfl

end handlesR

section crashArms
open Perennial.EtcdGrove.Robust
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (D3-16) **The crash's view of `Finalize`'s one-shot**: at `true`, the pending one-shot (`preFinG`: the caller holds
`preFinU`, so `Finalize` has not run); at `false`, nothing (a crash after `Finalize`, or one that does not need it). -/
def bFinU (b : Bool) (γpf : GName) : IProp GF :=
  if b then preFinG γpf else iprop(emp)

/-- At `true`, the pending one-shot refutes the shot, so a staged payload's disjunct is its pre-`Create` fact. -/
theorem bFinU_pre (b : Bool) (γpf : GName) (P : Prop) :
    bFinU (GF := GF) b γpf ∗ (finShotG γpf ∨ ⌜P⌝) ⊢ ⌜b = true → P⌝ := by
  cases b
  · iintro -; ipureintro; intro h; cases h
  · unfold bFinU
    simp only [↓reduceIte]
    iintro ⟨Hp, (#Hs | %hp)⟩
    · iexfalso; iapply preFinG_finShotG $$ [Hp]; iframe Hp Hs
    · ipureintro; intro _; exact hp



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
  ihave Hkeep : iprop(snapDirKeepR (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γsd img
      (snapRmM (hG := ⟨G, atCtxD L⟩) g.γrm)) $$ [Htok]
  · iunfold snapHandleU at Hsh
    icases Hsh with ⟨%γl, %γh, #Hinv, #Hacc⟩
    iunfold snapDirKeepR
    iexists γk, γl, γh
    iframe Hinv Htok Hacc
  iunfold dataKeptW at Hkept
  isimp only [DataNU.toN_R, DataNU.toN_dd] at Hkept
  ihave Hkeep := snapCrash.keepInput_keepR (atCtxD L) _ _ _ _ $$ Hkeep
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
    (hnd : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"])
    (hnm : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"])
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
          dataSnapDbIdleHU (hG := ⟨G, atCtxD L'⟩) (namesOf V' js (.only [go!"db"])) blank o ∗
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
    with ⟨Hjd', Hjm', #Hsp', #Hsm', #Hsdm', Hdo, Hslots, HdbN, Hcall'⟩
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
    isplitr
    · ipureintro
      exact ⟨namesOf_nil_settled V' hV2 jd _, namesOf_nil_settled V' hV2 jm _,
        dataLeftNamesU_namesOf V' hV2 jd jm hnd hnm⟩
    iframe Hsdm' Hsm' Hjd' Ht1 Hjm' Ht2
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


/-- **The open backend's crash from its commit invariant** (I-B, I-F; `Robust.dataBk_crash` at the staged payload
`KBp γpf`): the invariant opened with the body's later credit and closed on its crashed side with the token; every side
of its body (running, stopped with the record, closed with the durable file `Close` left) leaves the file at the durable
data or the pending commit's, both boot stages and, unless `Finalize` has started, pre-`Create` images (`KBp`,
D3-16). -/
theorem dataBkU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (γpf γt : GName) (i0 J : Ino) (o : DataO)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗ bkHandleU (hG := ⟨G, atCtxD L⟩) γpf (γt, i0, o) -∗
      token (GF := GF) γt -∗ token (GF := GF) o.γq -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D' : backend.Data, ⌜bootStageB D'⌝ ∗ (finShotG γpf ∨ ⌜bkPreImageU D'⌝) ∗ bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hlc #Hcr #Hbk Htok Hq Hr
  iunfold bkHandleU at Hbk
  icases Hbk with ⟨%γb, %P, %W, %Pk, %IC, %Out, %gic, %gout, #Hinv, #Htag⟩
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : backend.Data, dbCrashKeepA γb.db i0 Dl Dn ∗ KBp (GF := GF) γpf Dl Dn) ∨
      (∃ Dl Dn : backend.Data, dbFileDurCI i0 Dn ∗ KBp (GF := GF) γpf Dl Dn))) $$ [Htok Hq Hlc]
  · iunfold cmtInvKc at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hb Hclose
    imod lc_fupd_elim_later $$ Hlc Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    icases cmtBodyLast_forget _ _ _ _ _ _ Last $$ Hb with Hb
    iunfold cmtBodyK at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -⟩ | Hsw | ⟨-, -, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod backend.inoPark_agree γb.db i0 o.γq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · -- (#92 landing 2b-3 stage 2) a crash during the swap: the record or the old file durable
      icases backend.cmtSwapK_crash _ _ _ _ _ $$ Hsw with ⟨%Dl, %Dc, %i, Hi, Hrec, HK⟩
      imod backend.inoPark_agree γb.db i0 o.γq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      icases Hrec with (Hrec | Hfd)
      · ileft; iexists Dl, Dc; iframe HK; iapply backend.dbCrashKeepA_of _ _ _ _ $$ Hrec
      · iright; iexists Dl, Dc; iframe Hfd HK
    · imod backend.inoPark_agree γb.db i0 o.γq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · imod backend.inoPark_agree γb.db i0 o.γq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe HK
      iapply backend.dbFileDurC_CI _ _ $$ Hfd
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  imod Hbody with Hbody
  icases Hbody with (⟨%Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · iunfold KBp at HK
    icases HK with ⟨%hK, Hpf⟩
    icases backend.dbCrashKeepA_R _ _ _ _ $$ Hrec with ⟨%γr, Hrec, -⟩
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γr i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    rcases hD' with rfl | rfl
    · isplitr; · ipureintro; exact hK.1
      icases Hpf with (#Hs | %hp)
      · ileft; iexact Hs
      · iright; ipureintro; exact hp.1
    · isplitr; · ipureintro; exact hK.2
      icases Hpf with (#Hs | %hp)
      · ileft; iexact Hs
      · iright; ipureintro; exact hp.2
  · iunfold KBp at HK
    icases HK with ⟨%hK, Hpf⟩
    isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact hK.2
    isplitl [Hpf]
    · icases Hpf with (#Hs | %hp)
      · ileft; iexact Hs
      · iright; ipureintro; exact hp.2
    iexact Hf'

/-- **The crash-mode open's record across the crash** (I-B, I-F; `Robust.dataRec_crash` at `KBp γpf`): the record and
the body's token make `bkRecTok`, whose crash law (the body's two credits) leaves bbolt's crash record or the durable
file the crash-mode `Close` left, at a boot stage and, unless `Finalize` has started, a pre-`Create` image (D3-16). -/
theorem dataRecU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool)
    (V' : Hist) (γpf : GName) (i0 J : Ino) (Dd : backend.Data) (γo : GName) (o : DataO)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hent : V'.now.entry J go!"db" = some (.file i0)) (hi : i0 ∉ Dx) :
    ⊢ £ 1 -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      recHandleU (hG := ⟨G, atCtxD L⟩) γpf (i0, Dd, γo, o) -∗ token (GF := GF) γo -∗ token (GF := GF) o.γq -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
      ∃ D' : backend.Data, ⌜bootStageB D'⌝ ∗ (finShotG γpf ∨ ⌜bkPreImageU D'⌝) ∗ bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hl1 Hl2 #Hcr #Hrh Htok Hq Hr
  iunfold recHandleU at Hrh
  icases Hrh with ⟨%KB, %IC, %Out, %gic, %gout, %P, %W, %Pk, %hKB, #Hra⟩
  subst hKB
  imod backend.bkRecAt_crash i0 Dd (KBp γpf) IC Out gic gout γo o.γq P W Pk $$ [Htok Hq Hl1 Hl2] with ⟨-, Hbody⟩
  · iframe Hra Htok Hq Hcr Hl1 Hl2
  icases Hbody with (⟨%γd, %Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · iunfold KBp at HK
    icases HK with ⟨%hK, Hpf⟩
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γd i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    rcases hD' with rfl | rfl
    · isplitr; · ipureintro; exact hK.1
      icases Hpf with (#Hs | %hp)
      · ileft; iexact Hs
      · iright; ipureintro; exact hp.1
    · isplitr; · ipureintro; exact hK.2
      icases Hpf with (#Hs | %hp)
      · ileft; iexact Hs
      · iright; ipureintro; exact hp.2
  · iunfold KBp at HK
    icases HK with ⟨%hK, Hpf⟩
    isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact hK.2
    isplitl [Hpf]
    · icases Hpf with (#Hs | %hp)
      · ileft; iexact Hs
      · iright; ipureintro; exact hp.2
    iexact Hf'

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
(`dataBkU_crash`: a boot stage) and the snapshot directory's (`dataSnapU_crash`), from the registry read once. (D3-16)
At `b`, with `Finalize`'s pending one-shot (`bFinU`), the backend left is also a pre-`Create` image (`dataCrashCU`). -/
theorem dataMovedU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA) (b : Bool)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))
    (hok : dataAbsOkU d) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 1 -∗ £ 1 -∗
      dataHU c img g -∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 -∗ dataBodyU c img g d .moved -∗ bFinU b g.γpf ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none ∧ (b = true → dataCrashCU d d')⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hc1 Hc2 #HH Ha Hb Hpfb
  isimp only [dataBodyU] at Hb
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %hdbt, Hdirs, #Hsp, Hdn, Hbo, Hcq, -, Hsnaps⟩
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
  obtain ⟨hn1, ht1, hm1⟩ := hP
  rcases hm1 with ⟨hmn, -⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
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
  have hn1' : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"] :=
    fun b hb => hn1 b (by rw [← eD']; exact hb)
  have hn2' : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"] :=
    fun b hb => hn2 b (by rw [← eM']; exact hb)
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
    (fun o => ∃ Db, o = some Db ∧ bootStageB Db ∧ (b = true → bkPreImageU Db)) jd jm J true iprop(emp) hrd hfs hV2 hw h1' h2 htd htm
    hn1' hn2' (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
  imod hmd $$ Hr Hsi' HJs Hown [Hlc Htok Hcq Hc2 Ha Hkept Htk Hpfb]
    with ⟨%D', %o, %hΦ, Hidle, -, #Hsp', Hr⟩
  · iintro %Dx %hDx Hr Hdo Hslots
    have hi0 : i0 ∉ Dx := fun hm => hDx i0 hm go!"db" hdb
    imod dataBkU_crash Q L L' Dx true V' g.γpf γt i0 J g.toG.o hQ nec hdb hi0 $$ Hlc Hcr Hbk Htok Hcq Hr
      with ⟨%Db, %hb, Hpf, Hfile, Hr⟩
    ihave %hpre := bFinU_pre b g.γpf (bkPreImageU Db) $$ [Hpfb Hpf]
    · iframe Hpfb Hpf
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
    isplitr; · ipureintro; exact ⟨Db, rfl, hb, hpre⟩
    isplitl [Hfile]
    · unfold dataSnapDbIdleHU; iright; iexists i0
      isplitr; · ipureintro; rw [namesOf_cur_mem V' J _ _ (by simp [NameSet.Mem])]; exact hdb
      simp only [Option.getD_some]
      unfold dataSnapFileU bbolt.fileHoldsMDurCI
      icases Hfile with (Hf | ⟨%h0, Hf⟩)
      · iright; iright
        isplitr; · ipureintro; rfl
        iexact Hf
      · ileft; isplitr; · ipureintro; exact h0
        iright; isplitr; · ipureintro; rfl
        iexact Hf
    isplitl [Hraw]; · iexact Hraw
    isplitr; · iempintro
    rw [show D4 ++ [i0] ++ Dx = D4 ++ i0 :: Dx by simp]; iexact Hr
  obtain ⟨Db, rfl, hb, hpre⟩ := hΦ
  imodintro
  iexists d.crashTo (some Db)
  isplitr
  · ipureintro
    obtain ⟨h1, h2⟩ := dataCrashC_crashTo (X := some Db) hok (fun D0 h => .inl (by cases h; exact hb))
    exact ⟨h1, h2, fun hbt =>
      (dataCrashCU_crashTo (X := some Db) hok (fun D0 h => .inl (by cases h; exact ⟨hb, hpre hbt⟩))).1⟩
  isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
  iright; iexists jd, J; iframe Hsp'; ipureintro; exact hrd


/-- **`opened` across the crash** (row D6; `Robust.dataBody_crash_opened` without the overlay): route (A)'s claims
(`member` and `member/snap` kept, the made rows' `dataMkDur`); the pending name `db` lost (no backend) or naming the
record's file, whose crash (`dataRecU_crash`, the body's two credits) leaves a boot stage; the snapshot directory from
its handle, read with the record's in one opening. (D3-16) At `b`, with `Finalize`'s pending one-shot (`bFinU`), the
backend left is also a pre-`Create` image (`dataCrashCU`). -/
theorem dataOpenedU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA) (b : Bool)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))
    (hok : dataAbsOkU d) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 1 -∗ £ 1 -∗
      dataHU c img g -∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 -∗ dataBodyU c img g d .opened -∗ bFinU b g.γpf ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none ∧ (b = true → dataCrashCU d d')⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hc1 Hc2 #HH Ha Hb Hpfb
  isimp only [dataBodyU] at Hb
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %htie, Hdirs, Hop, Hcq, Hsnaps⟩ |
    ⟨%jd, %jm, %js, %hd, %hm, %hs, %n, %i0, %Dsp, %Dl, %Dc, %hsp, #Hlb, #Hsp, #Hsdm, #Hsm, Hcd, Hcm, Hdbn, -, Hop,
      Hcq, Hsnaps⟩)
  rotate_left
  · -- (D3-17) the open over a crashed first start's spine: the spine arm's crash (`dataFirstLeftU_crash`'s claims and
    -- spine) with the record's (`dataRecU_crash`, as the `dataDirs` arm)
    obtain ⟨hdbt, hrd, -, -, -, htd0, htm0, hln⟩ := hsp
    ihave #Hsi : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
    · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
    imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
    have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
      Robust.snapDirOf_joinPath_root hRok hrd
    have hfit := snap.pathFits_snapDBPath hdf
    -- the spine and the member directory of the claims
    imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D true V' g.R ⊤ (by simp) [go!"member", go!"snap"] jd js
      $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
    obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
    imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D true V' g.R ⊤ (by simp) [go!"snap"] jm js
      $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
    have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
    have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
    have h2m : V'.now.entry jm go!"snap" = some (.dir js) := ejm ▸ h2
    -- the half claims, by region
    ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own (1 : Qp).half),
        ((jm, NameSet.except [go!"snap"], hm), DFrac.own (1 : Qp).half),
        ((js, NameSet.only [go!"db"], hs), DFrac.own (1 : Qp).half)] $$ [Hcd Hcm Hdbn]
    · iunfold osClaims
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcd]; · iexact Hcd
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hcm]; · iexact Hcm
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hdbn]; · iexact Hdbn
      iapply BigSepL.bigSepL_nil.2; iempintro
    imod crashRest_region' Q (atCtxD L) (atCtxD L') D true V' g.R _ n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
      with ⟨%hRC, Hr, -⟩
    obtain ⟨K, -, hK2, hK3⟩ := hRC
    have eT : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
      hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
    have eTm : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
      hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
    have eS : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
      hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])
    have hKs : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y :=
      hK2 (js, NameSet.only [go!"db"], hs) (by simp)
    have htd : touchP (V'.now.entry jd) := by unfold touchP; rw [eT]; exact htd0 K
    have htm : touchP (V'.now.entry jm) := by unfold touchP; rw [eTm]; exact htm0 K
    have hnms := dataLeftNamesU_entry (T := V'.now) K hln
      (fun b hb => hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))
      (fun b hb => hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))
    -- the opened `db`: the name pending at the record's inode
    isimp only [dataDbOpened] at Hop
    icases Hop with ⟨%hop, %γo, #Hpin, Htok, Hl1, Hl2, -⟩
    have hpn := hop.2 K hKs
    -- the registry, read once: the snapshot directory's handle and the record
    isimp only [dataSnapsB, ↓reduceIte] at Hsnaps
    icases Hsnaps with ⟨%γk, #Hps, Htk⟩
    imod dataHU_snapRec c img g γk (i0, Dsp, γo, g.toG.o) $$ Hc1 HH Hps Hpin with ⟨#Hsh, #Hrh⟩
    -- the snapshot directory kept by the spine
    have hks := dataKeptW_of_spine (G := G) Q L L' D true V' (c.toN g.R) jd js hRok hrd hsd
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hks
    imod hks $$ Hsi Hr Hsp with ⟨%hlkJ, Hkept, Hr⟩
    have hk : callKey g.R (config.snapDirOf c.dd) = callKey g.R c.dd := by
      rw [hsd]; exact callKey_joinPath hRok hrd _
    ihave Hown : dataSnapOwnJ L' (c.toN g.R) $$ [Hcp]
    · iunfold dataSnapOwnJ; iframe Hos; rw [DataNU.toN_R, DataNU.toN_dd, hk]; iexact Hcp
    have hmd := dataIdleU_made (G := G) Q L L' D true V' Js (c.toN g.R) img
      (fun o => o = none ∨ ∃ Db, o = some Db ∧ bootStageB Db ∧ (b = true → bkPreImageU Db)) jd jm js true iprop(emp)
      hrd hfs hV2 hw h1m h2m htd htm hnms.1 hnms.2 (hJs jd hrd) hsd hfit (hD jd hrd)
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
    imod hmd $$ Hr Hsi' HJs Hown [Hl1 Hl2 Htok Hcq Hc2 Ha Hkept Htk Hpfb]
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
        · unfold dataSnapDbIdleHU; ileft; ipureintro
          exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, rfl⟩
        isplitl [Hraw]; · iexact Hraw
        isplitr; · iempintro
        iexact Hr
      have hdb : V'.now.entry js go!"db" = some (.file i0) := by rw [eS]; exact hf0
      have hi0 : i0 ∉ Dx := fun hm => hDx i0 hm go!"db" hdb
      imod dataRecU_crash Q L L' Dx true V' g.γpf i0 js Dsp γo g.toG.o hQ nec hdb hi0 $$ Hl1 Hl2 Hcr Hrh Htok Hcq Hr
        with ⟨%Db, %hb, Hpf, Hfile, Hr⟩
      ihave %hpre := bFinU_pre b g.γpf (bkPreImageU Db) $$ [Hpfb Hpf]
      · iframe Hpfb Hpf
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
      isplitr; · ipureintro; exact .inr ⟨Db, rfl, hb, hpre⟩
      isplitl [Hfile]
      · unfold dataSnapDbIdleHU; iright; iexists i0
        isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hdb
        simp only [Option.getD_some]
        unfold dataSnapFileU bbolt.fileHoldsMDurCI
        icases Hfile with (Hf | ⟨%h0, Hf⟩)
        · iright; iright
          isplitr; · ipureintro; rfl
          iexact Hf
        · ileft; isplitr; · ipureintro; exact h0
          iright; isplitr; · ipureintro; rfl
          iexact Hf
      isplitl [Hraw]; · iexact Hraw
      isplitr; · iempintro
      rw [show D4 ++ [i0] ++ Dx = D4 ++ i0 :: Dx by simp]; iexact Hr
    imodintro
    iexists d.crashTo o
    isplitr
    · ipureintro
      obtain ⟨h1, h2⟩ := dataCrashC_crashTo (X := o) hok (fun D0 h => by
        rcases hΦ with rfl | ⟨Db, rfl, hb, -⟩
        · cases h
        · cases h; exact .inl hb)
      refine ⟨h1, h2, fun hbt => (dataCrashCU_crashTo (X := o) hok (fun D0 h => ?_)).1⟩
      rcases hΦ with rfl | ⟨Db, rfl, hb, hp⟩
      · cases h
      · cases h; exact .inl ⟨hb, hp hbt⟩
    isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
    iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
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
  obtain ⟨hn1, ht1, hm1⟩ := hP
  rcases hm1 with ⟨hmn, -⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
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
  have hn1' : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"] :=
    fun b hb => hn1 b (by rw [← eD]; exact hb)
  have hn2' : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"] :=
    fun b hb => hn2 b (by rw [← eM]; exact hb)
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
    (fun o => o = none ∨ ∃ Db, o = some Db ∧ bootStageB Db ∧ (b = true → bkPreImageU Db)) jd jm js true iprop(emp) hrd hfs hV2 hw hem hes htd htm
    hn1' hn2' (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
  imod hmd $$ Hr Hsi' HJs Hown [Hl1 Hl2 Htok Hcq Hc2 Ha Hkept Htk Hpfb]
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
      · unfold dataSnapDbIdleHU; ileft; ipureintro
        exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, rfl⟩
      isplitl [Hraw]; · iexact Hraw
      isplitr; · iempintro
      iexact Hr
    have hdb : V'.now.entry js go!"db" = some (.file i0) := by rw [eS]; exact hf0
    have hi0 : i0 ∉ Dx := fun hm => hDx i0 hm go!"db" hdb
    imod dataRecU_crash Q L L' Dx true V' g.γpf i0 js Dd γo g.toG.o hQ nec hdb hi0 $$ Hl1 Hl2 Hcr Hrh Htok Hcq Hr
      with ⟨%Db, %hb, Hpf, Hfile, Hr⟩
    ihave %hpre := bFinU_pre b g.γpf (bkPreImageU Db) $$ [Hpfb Hpf]
    · iframe Hpfb Hpf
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
    isplitr; · ipureintro; exact .inr ⟨Db, rfl, hb, hpre⟩
    isplitl [Hfile]
    · unfold dataSnapDbIdleHU; iright; iexists i0
      isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hdb
      simp only [Option.getD_some]
      unfold dataSnapFileU bbolt.fileHoldsMDurCI
      icases Hfile with (Hf | ⟨%h0, Hf⟩)
      · iright; iright
        isplitr; · ipureintro; rfl
        iexact Hf
      · ileft; isplitr; · ipureintro; exact h0
        iright; isplitr; · ipureintro; rfl
        iexact Hf
    isplitl [Hraw]; · iexact Hraw
    isplitr; · iempintro
    rw [show D4 ++ [i0] ++ Dx = D4 ++ i0 :: Dx by simp]; iexact Hr
  imodintro
  iexists d.crashTo o
  isplitr
  · ipureintro
    obtain ⟨h1, h2⟩ := dataCrashC_crashTo (X := o) hok (fun D0 h => by
      rcases hΦ with rfl | ⟨Db, rfl, hb, -⟩
      · cases h
      · cases h; exact .inl hb)
    refine ⟨h1, h2, fun hbt => (dataCrashCU_crashTo (X := o) hok (fun D0 h => ?_)).1⟩
    rcases hΦ with rfl | ⟨Db, rfl, hb, hp⟩
    · cases h
    · cases h; exact .inl ⟨hb, hp hbt⟩
  isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
  iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd


/-- **`first` at a crashed first start's spine across the crash** (row D6; `Robust.dataBody_crash_firstLeft` without the
overlay): the half claims crossed by region (the probes' kinds from `touchAllU`, the `db` entry from the claim: at rest
the settled `hs0`'s, in `removeBackendDurably`'s window the unlink kept (no backend) or lost (`hs0`'s file)), the member
directory tied to the spine (`TreeWf`), then `dataIdleU_crash3W` with the snapshot directory crossed from its handle
(`dataSnapU_crash`). -/
theorem dataFirstLeftU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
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
      dataHU c img g -∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 -∗ dataFirstLeftU c img g d ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashCU d d' ∧ d'.pend = .none⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hc1 Hc2 #HH Ha Hb
  iunfold dataFirstLeftU at Hb
  icases Hb with ⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %Dd0, %hp, #Hlb, Hwin, #Hsp, Hdbn, Hdbi, -, -, Hsnaps,
    ⟨%jm, %hd, %hm, ⟨%htd0, %htm0, %hln⟩, -, #Hsm, Hcd, Hcm, -⟩⟩
  obtain ⟨ha, hrd, -, -, -, hset0⟩ := hp
  have had : a.db = d.db := by rcases ha with rfl | ⟨-, rfl⟩ <;> rfl
  ihave #Hsi : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
  · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  -- the spine and the member directory of the claims
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D true V' g.R ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') D true V' g.R ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  -- the half claims, by region
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own (1 : Qp).half),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own (1 : Qp).half),
      ((js, NameSet.only [go!"db"], hs), DFrac.own (1 : Qp).half)] $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D true V' g.R _ n ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have eT : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eTm : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have eDb : V'.now.entry js go!"db" = hs.valAfter js K go!"db" :=
    hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])
  have hKs : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y :=
    hK2 (js, NameSet.only [go!"db"], hs) (by simp)
  have htd : touchP (V'.now.entry jd) := by unfold touchP; rw [eT]; exact htd0 K
  have htm : touchP (V'.now.entry jm) := by unfold touchP; rw [eTm]; exact htm0 K
  -- (OPEN2-1) the names off the spine, at the crash's `K`
  have hnms := dataLeftNamesU_entry (T := V'.now) K hln
    (fun b hb => hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))
    (fun b hb => hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))
  -- the `db` entry: at rest, or in the removal window (the unlink kept or lost)
  ihave Hdb : iprop(∃ (hsX : NamesH) (o : Option backend.Data), ⌜V'.now.entry js go!"db" = hsX.cur !! go!"db" ∧
      (o = none ∨ o = d.db)⌝ ∗ dataSnapDbIdleHU hsX blank o) $$ [Hwin Hdbi]
  · icases Hwin with (⟨%hw0, -⟩ | ⟨%hw1, -⟩)
    · obtain ⟨e, -⟩ := hw0
      iexists hs0, a.db
      isplitr
      · ipureintro
        refine ⟨?_, .inr had⟩
        rw [eDb, e]; exact hset0 K (by rw [← e]; exact hKs) go!"db"
      iexact Hdbi
    obtain ⟨⟨i, x, s, rfl⟩, -, -⟩ := hw1
    have hK0 : ∀ y e E, (y, e, E) ∈ hs0.ents → y < n → K y := fun y e E hy hl =>
      hKs y e E (by simp only [NamesH.log]; exact List.mem_append_left _ hy) hl
    by_cases hkx : K x ∧ (rmFileEnt js go!"db" i s).op.Writes js go!"db"
    · iexists hs0.log x (rmFileEnt js go!"db" i s) (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs0.cur)), none
      have hnone : (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs0.cur)) !! go!"db" = none := by
        rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), GMap.lookup_delete]
      isplitr
      · ipureintro
        refine ⟨?_, .inl rfl⟩
        rw [eDb, valAfter_log_lastUC _ _ _ _ _ _ _ hkx.1 hkx.2]
        rfl
      unfold dataSnapDbIdleHU; ileft; ipureintro; exact ⟨hnone, rfl⟩
    · iexists hs0, a.db
      isplitr
      · ipureintro
        refine ⟨?_, .inr had⟩
        rw [eDb, valAfter_log_skipUC _ _ _ _ _ _ _ hkx]
        exact hset0 K hK0 go!"db"
      iexact Hdbi
  icases Hdb with ⟨%hsX, %o, ⟨%eDbX, %ho⟩, Hdbi'⟩
  -- the snapshot directory's handle, read from the registry
  isimp only [dataSnapsB, ↓reduceIte] at Hsnaps
  icases Hsnaps with ⟨%γk, #Hps, Htk⟩
  imod dataHU_snap c img g γk $$ Hc1 HH Hps with #Hsh
  have hk : callKey g.R (config.snapDirOf c.dd) = callKey g.R c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : dataSnapOwnJ L' (c.toN g.R) $$ [Hcp]
  · iunfold dataSnapOwnJ; iframe Hos; rw [DataNU.toN_R, DataNU.toN_dd, hk]; iexact Hcp
  have hc3 := dataIdleU_crash3W (G := G) Q L L' D true V' Js (c.toN g.R) img o jd jm js hsX blank iprop(emp) hrd eDbX
    hfs hV2 hw h1m htd htm hnms.1 hnms.2 (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hc3
  imod hc3 $$ Hr Hsi Hsi' HJs Hown Hsp Hdbi' [Hc2 Ha Htk] with ⟨%D', Hidle, -, #Hsp', Hr⟩
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    ihave Hkept : iprop(dataKeptW L (c.toN g.R) V') $$ []
    · iunfold dataKeptW
      simp only [DataNU.toN_R, DataNU.toN_dd]
      iintro %dq %j Hp
      iunfold snapCrash.snapDirKeptF at Hk
      ihave %h := Hk $$ Hp
      imodintro; iframe Hp; ipureintro; exact h
    imod dataSnapU_crash Q L L' Dx true V' c img g γk js nec hV2 hJ (fun x hx => (hDx x hx).1)
      (fun x hx => (hDx x hx).2) $$ Hc2 Hcr Hsh Htk Ha Hkept Hsi Hdo Hslots Hr with ⟨%D4, Hraw, Hr⟩
    imodintro
    iexists D4
    iframe Hraw Hr
  imodintro
  iexists d.crashTo o
  isplitr
  · ipureintro
    refine dataCrashCU_crashTo hok (fun D0 h => ?_)
    rcases ho with rfl | rfl
    · cases h
    · exact .inr (.inl h)
  isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
  iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd


/-- (F-D4-5) **The body's half claims of `first` at the window flag `w`**: route (A)'s (`dataClA`, on `js` only `db`)
out of the window, the slot's (`dataCl`, `js` whole) in it. -/
def dataClWU (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) : List (Claim × DFrac) :=
  if w then dataCl jd cd ms else dataClA jd cd ms

theorem dataClWU_hs (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ((dataClWU w jd cd ms).map (·.1)).map (·.2.2) = dataHs cd ms := by
  cases w
  · simp only [dataClWU, Bool.false_eq_true, ↓reduceIte]; exact dataClA_hs jd cd ms
  · simp only [dataClWU, ↓reduceIte]; exact dataCl_hs jd cd ms

theorem dataClWU_claims (L : GooseLocalGS GF) (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    DirCl.own (hG := ⟨G, L⟩) jd (1 : Qp).half cd ∗ dataSubRowFU (hG := ⟨G, L⟩) w ms ⊢
      osClaims L (dataClWU w jd cd ms) := by
  cases w
  · simp only [dataClWU, dataSubRowFU, Bool.false_eq_true, ↓reduceIte]
    exact dataClA_claims L jd cd ms
  · simp only [dataClWU, dataSubRowFU, ↓reduceIte]
    iintro ⟨H1, %_, H2⟩
    iapply dataCl_claims L jd cd ms
    iframe H1 H2

theorem dataClWU_jd (w : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) :
    ∀ x ∈ dirClL jd cd, x ∈ dataClWU w jd cd ms := by
  intro x hx
  cases w <;> rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataClWU, dataCl, dataClA, hx]

theorem dataClWU_jm (w : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (ss : Option (Ino × NamesH)) :
    ∀ x ∈ dirClL jm cm, x ∈ dataClWU w jd cd (some (jm, cm, ss)) := by
  intro x hx
  cases w <;> rcases ss with _ | ⟨js, hs⟩ <;> simp [dataClWU, dataCl, dataClA, hx]

theorem dataClWU_js (w : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    ∃ N : NameSet, N.Mem go!"db" ∧ (w = true → ∀ b, N.Mem b) ∧
      (js, N, hs) ∈ (dataClWU w jd cd (some (jm, cm, some (js, hs)))).map (·.1) := by
  cases w
  · refine ⟨.only [go!"db"], by simp [NameSet.Mem], ?_, by simp [dataClWU, dataClA]⟩
    intro h; exact absurd h (by decide)
  · refine ⟨.except [], by simp [NameSet.Mem], ?_, by simp [dataClWU, dataCl]⟩
    intro _ b; simp [NameSet.Mem]

/-- A claim history naming the file `i` at `db` alone, nothing logged (what the window's row is read at, at one crash). -/
def oneDbH (i : Ino) : NamesH :=
  ⟨(∅ : Ents).insert go!"db" (.file i), [], (∅ : Ents).insert go!"db" (.file i)⟩

theorem oneDbH_valAfter (js i : Ino) (K : Nat → Prop) :
    (oneDbH i).valAfter js K go!"db" = some (.file i) := by
  simp [oneDbH, NamesH.valAfter]

/-- (F-D4-5) **The window's row read at a crash keeping the `mkdir`** as a settled row at the one-file history: what
`Robust.dbKeepF_crashD` crosses. -/
theorem dbKeepFSXU_keepF (L : GooseLocalGS GF) (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool)
    (D : bbolt.Data) (K : Nat → Prop) (i : Ino) (hKx : K x) (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hf : hs.valAfter js K go!"db" = some (.file i)) :
    dbKeepFSXU (G := G) (L := L) x js hs n blank D ⊢ dbKeepF (G := G) (L := L) js (oneDbH i) n blank D := by
  unfold dbKeepFSXU dbKeepF
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hv2 Ht
  isplitr
  · ipureintro
    intro K' _ i' hi'
    rw [oneDbH_valAfter] at hi'
    cases hi'
    exact ht K hKx hK i hf
  isplitr; · ipureintro; exact hwf
  iapply Robust.dbIdleS_weak; iexact Hid

/-- (D3-19) **The window's row read at a crash keeping the `mkdir`** as a settled row at the one-file history, not
weakened (`dbIdleS`): what `dbKeepFS_crashDU` crosses. -/
theorem dbKeepFSXU_keepFS (L : GooseLocalGS GF) (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool)
    (D : bbolt.Data) (K : Nat → Prop) (i : Ino) (hKx : K x) (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hf : hs.valAfter js K go!"db" = some (.file i)) :
    dbKeepFSXU (G := G) (L := L) x js hs n blank D ⊢ dbKeepFS (G := G) (L := L) js (oneDbH i) n blank D := by
  unfold dbKeepFSXU dbKeepFS
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hv2 Ht Hid
  isplitr
  · ipureintro
    intro K' _ i' hi'
    rw [oneDbH_valAfter] at hi'
    cases hi'
    exact ht K hKx hK i hf
  ipureintro; exact hwf

/-- **`first` across the crash** (row D6; `Robust.dataBody_crash_first` without the overlay, with `bootstrapSnapshot`'s
window, F-D4-5): the half claims crossed by region (`dataClWU`); `member` or `member/snap` lost: arms 1-2 with the
snapshot map's authority (out of the window the row made nothing, the made rows' `dataMkDur`; in it the body holds it);
`member/snap` kept: the `db` row (settled, or at the window's `mkdir`, `dbKeepFSXU_keepF`) and the snapshot directory
from its handle (`dataSnapU_crash`; out of the window) or rebuilt raw from the new generation's claims (in it:
`snapCrash.snapDirRawNA_fresh`, its names from `dataWinHU`, joined with the authority). The spine arm:
`dataFirstLeftU_crash`. -/
theorem dataFirstU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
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
      dataHU c img g -∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 -∗ dataBodyU c img g d .first ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashCU d d' ∧ d'.pend = .none⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hc1 Hc2 #HH Ha Hb
  isimp only [dataBodyU] at Hb
  icases Hb with (Hb | Hb)
  rotate_left
  · iapply dataFirstLeftU_crash Q hQ L L' D Js V' c img g d hfs hdf hV2 hw hJs hD hok
      $$ Hr Hcr Hsi' HJs Hos Hcp Hc1 Hc2 HH Ha Hb
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdb, Hsnaps, Hauth, -⟩
  obtain ⟨ha, hft, -, hmk⟩ := htie
  have had : a.db = d.db := by rcases ha with rfl | ⟨-, rfl⟩ <;> rfl
  iunfold dataDirsFU at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsub, #Hlb, -⟩
  obtain ⟨hrd, -, -, -, hH, hWin⟩ := hdirs
  have hrd : (c.dd, jd) ∈ g.R := hrd
  ihave #Hsi : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
  · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  ihave Hcl := dataClWU_claims (atCtxD L) w jd cd ms $$ [Hcd Hsub]
  · iframe Hcd Hsub
  imod crashRest_region' Q (atCtxD L) (atCtxD L') D true V' g.R (dataClWU w jd cd ms) n ⊤ (by simp)
    $$ Hsi Hr Hcl Hlb with ⟨%hRC, Hr, Hcl⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have hKc : ∀ cc ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ cc.ents → y < n → K y := fun cc hc y x X hy hlt => by
    rw [← dataClWU_hs w jd cd ms] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact hK2 c0 hc0 y x X hy hlt
  have hP := hH K hKc
  have eD : ∀ b, V'.now.entry jd b = cd.val jd K b :=
    dirClL_val V'.now.entry jd cd K _ (dataClWU_jd w jd cd ms) hK3
  obtain ⟨hn1, ht1, hm1⟩ := hP
  have hn1' : ∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"] :=
    fun b hb => hn1 b (by rw [← eD]; exact hb)
  have htd : touchP (V'.now.entry jd) := by unfold touchP; rw [eD]; exact ht1
  have hk : callKey g.R (config.snapDirOf c.dd) = callKey g.R c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  rcases hm1 with ⟨hmn, -⟩ | ⟨jm, cm, ss, rfl, hmem, hn2, ht2, hs2⟩
  · -- `member` lost: arm 1
    have hmf : w = false → Robust.DataSub.snapMade ms = false := by
      intro hw0
      rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> try rfl
      exfalso
      have h := (hmk hw0 rfl K hKc jm cm js hs rfl).1
      rw [hmn] at h; cases h
    ihave Hau := dataSnapAuthWU_auth c img w ms hmf $$ Hauth
    have hmd := dataIdleU_noSnap (G := G) Q L L' D true V' Js (c.toN g.R) img none jd hrd hV2 hw hn1' htd
      (hJs jd hrd) (hD jd hrd) rfl (.inl (by rw [eD]; exact hmn))
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
    imod hmd $$ Hr HJs Hau with ⟨%D', Hidle, Hr⟩
    imodintro
    iexists d.crashTo none
    isplitr; · ipureintro; exact dataCrashCU_crashTo hok (fun D0 h => by cases h)
    isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
    ileft; iexact Hcp
  have hem : V'.now.entry jd go!"member" = some (.dir jm) := by rw [eD]; exact hmem
  have eM : ∀ b, V'.now.entry jm b = cm.val jm K b :=
    dirClL_val V'.now.entry jm cm K _ (dataClWU_jm w jd cd jm cm ss) hK3
  have hn2' : ∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"] :=
    fun b hb => hn2 b (by rw [← eM]; exact hb)
  have htm : touchP (V'.now.entry jm) := by unfold touchP; rw [eM]; exact ht2
  rcases hs2 with ⟨hsn0, -⟩ | ⟨js, hs, rfl, hsnap, hdb3⟩
  · -- `member/snap` lost: arm 2
    have hmf : w = false → Robust.DataSub.snapMade (some (jm, cm, ss)) = false := by
      intro hw0
      rcases ss with _ | ⟨js, hs⟩
      · rfl
      exfalso
      have h := (hmk hw0 rfl K hKc jm cm js hs rfl).2
      rw [hsn0] at h; cases h
    ihave Hau := dataSnapAuthWU_auth c img w _ hmf $$ Hauth
    have hmd := dataIdleU_noSnap (G := G) Q L L' D true V' Js (c.toN g.R) img none jd hrd hV2 hw hn1' htd
      (hJs jd hrd) (hD jd hrd) rfl (.inr ⟨jm, hem, hn2', htm, by rw [eM]; exact hsn0⟩)
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
    imod hmd $$ Hr HJs Hau with ⟨%D', Hidle, Hr⟩
    imodintro
    iexists d.crashTo none
    isplitr; · ipureintro; exact dataCrashCU_crashTo hok (fun D0 h => by cases h)
    isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
    ileft; iexact Hcp
  -- `member/snap` kept, at `js`
  have hes : V'.now.entry jm go!"snap" = some (.dir js) := by rw [eM]; exact hsnap
  have hlkJ : lookupH g.R V' (config.snapDirOf c.dd) = some (.dir js) := by
    rw [hsd]; exact lookupH_snap_of hRok hrd hem hes
  obtain ⟨N, hNdb, hNall, hjsc⟩ := dataClWU_js w jd cd jm cm js hs
  have eS : V'.now.entry js go!"db" = hs.valAfter js K go!"db" := hK3 _ hjsc go!"db" hNdb
  have hKs : ∀ y x X, (y, x, X) ∈ hs.ents → y < n → K y := fun y x X hy hlt => hK2 _ hjsc y x X hy hlt
  -- the outcome of the `db` row's data `Dd`
  obtain ⟨oD, hoD, hoΦ⟩ : ∃ o : Option backend.Data, o.getD ∅ = Dd ∧
      ∀ D0, o = some D0 → (bootStageB D0 ∧ bkPreImageU D0) ∨ d.dbOut D0 := by
    rcases hft with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨d.db, by rw [← had]; exact h1, fun D0 h => .inr (.inl h)⟩
    · rcases ha with rfl | ⟨-, rfl⟩
      · exact ⟨some Dd, rfl, fun D0 h => by cases h; exact .inr (.inr h2)⟩
      · simp only [Option.some.injEq] at h2
        subst h2
        exact ⟨none, rfl, fun D0 h => by cases h⟩
  ihave Hown : dataSnapOwnJ L' (c.toN g.R) $$ [Hcp]
  · iunfold dataSnapOwnJ; iframe Hos; rw [DataNU.toN_R, DataNU.toN_dd, hk]; iexact Hcp
  cases w
  · -- out of the window: the made row, the snapshot directory's invariant
    isimp only [dataSnapsWU, dataSnapsB, Robust.DataSub.snapMade, Bool.false_eq_true, ↓reduceIte] at Hsnaps
    icases Hsnaps with ⟨%γk, #Hps, Htk⟩
    imod dataHU_snap c img g γk $$ Hc1 HH Hps with #Hsh
    have hko := dataKeptOnce (G := G) L (c.toN g.R) V' jd jm js cd cm (dataClWU false jd cd (some (jm, cm, some (js, hs))))
      (fun x hx => by
        rcases List.mem_append.1 hx with h | h
        · exact dataClWU_jd false jd cd _ x h
        · exact dataClWU_jm false jd cd jm cm _ x h) hrd hsd (dataLeftHA_all hH) hlkJ
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hko
    ihave Hkept := hko $$ Hsi Hcl
    isimp only [dataDbFirstFU, dataDbFirst] at Hdb
    icases Hdb with ⟨-, Hdbk, -⟩
    have hmd := dataIdleU_made (G := G) Q L L' D true V' Js (c.toN g.R) img
      (fun o => ∀ D0, o = some D0 → (bootStageB D0 ∧ bkPreImageU D0) ∨ d.dbOut D0) jd jm js blank iprop(emp) hrd hfs hV2 hw hem hes
      htd htm hn1' hn2' (hJs jd hrd) hsd hfit (hD jd hrd)
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
    imod hmd $$ Hr Hsi' HJs Hown [Hdbk Hc2 Ha Hkept Htk]
      with ⟨%D', %o, %hΦ, Hidle, -, #Hsp', Hr⟩
    · iintro %Dx %hDx Hr Hdo Hslots
      have hDt0 : ∀ x ∈ Dx, V'.now.entry js go!".touch" ≠ some (.file x) := fun x hx => hDx x hx _
      have hDs0 : ∀ x ∈ Dx, ∀ i, V'.now.entry js (snap.snapDBName i) ≠ some (.file x) := fun x hx _ => hDx x hx _
      rcases hdb3 with h0 | ⟨i, hi'⟩
      · imod dataSnapU_crash Q L L' Dx true V' c img g γk js nec hV2 hlkJ hDs0 hDt0
          $$ Hc2 Hcr Hsh Htk Ha Hkept Hsi Hdo Hslots Hr with ⟨%D4, Hraw, Hr⟩
        imodintro
        iexists D4, none
        isplitr; · ipureintro; intro D0 h; cases h
        isplitr
        · unfold dataSnapDbIdleHU; ileft; ipureintro
          exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, rfl⟩
        isplitl [Hraw]; · iexact Hraw
        isplitr; · iempintro
        iexact Hr
      have hent : V'.now.entry js go!"db" = some (.file i) := by rw [eS]; exact hi'
      have hi : i ∉ Dx := fun hm => hDx i hm go!"db" hent
      icases dbKeepFS_crashDU Q (atCtxD L) (atCtxD L') Dx true V' js hs n blank Dd K i hKs hent hi' hi
        $$ Hr Hdbk with ⟨Hdbl, Hr⟩
      have hDs : ∀ x ∈ i :: Dx, ∀ k, V'.now.entry js (snap.snapDBName k) ≠ some (.file x) := by
        intro x hx k
        rcases List.mem_cons.1 hx with rfl | hx
        · exact file_ne_of_ne hw hent (.inr (snapDBName_ne_db k).symm)
        · exact hDx x hx _
      have hDt : ∀ x ∈ i :: Dx, V'.now.entry js go!".touch" ≠ some (.file x) := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact file_ne_of_ne hw hent (.inr (by decide))
        · exact hDx x hx _
      imod dataSnapU_crash Q L L' (i :: Dx) true V' c img g γk js nec hV2 hlkJ hDs hDt
        $$ Hc2 Hcr Hsh Htk Ha Hkept Hsi Hdo Hslots Hr with ⟨%D4, Hraw, Hr⟩
      imodintro
      iexists D4 ++ [i], oD
      isplitr; · ipureintro; exact hoΦ
      isplitl [Hdbl]
      · unfold dataSnapDbIdleHU; iright; iexists i
        isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hent
        rw [hoD]; iexact Hdbl
      isplitl [Hraw]; · iexact Hraw
      isplitr; · iempintro
      rw [show D4 ++ [i] ++ Dx = D4 ++ i :: Dx by simp]; iexact Hr
    imodintro
    iexists d.crashTo o
    isplitr; · ipureintro; exact dataCrashCU_crashTo hok hΦ
    isplitl [Hidle]; · rw [DA.crashTo_db]; iexact Hidle
    iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  · -- in the window: the snapshot directory raw from the new generation's claims, with the map's authority
    obtain ⟨hWn, -⟩ := hWin rfl K hKc jm cm js hs rfl hmem hsnap
    have eW : ∀ b, V'.now.entry js b = hs.valAfter js K b := fun b => hK3 _ hjsc b (hNall rfl b)
    have hnd : ∀ b, b ≠ go!".touch" → b ≠ go!"db" → V'.now.entry js b = none := by
      intro b h1 h2
      rw [eW b]
      rcases hv : hs.valAfter js K b with _ | v
      · rfl
      · have hb := hWn b (by rw [hv]; rfl)
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hb
        rcases hb with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    ihave Hau := dataSnapAuthWU_auth c img true _ (fun h => by cases h) $$ Hauth
    isimp only [dataDbFirstFU] at Hdb
    icases Hdb with ⟨%x, %hwk, Hdbk, -⟩
    have hKx := hwk K hKc jm cm js hs rfl hmem hsnap
    have hmd := dataIdleU_made (G := G) Q L L' D true V' Js (c.toN g.R) img
      (fun o => ∀ D0, o = some D0 → (bootStageB D0 ∧ bkPreImageU D0) ∨ d.dbOut D0) jd jm js blank iprop(emp) hrd hfs hV2 hw hem hes
      htd htm hn1' hn2' (hJs jd hrd) hsd hfit (hD jd hrd)
    simp only [DataNU.toN_R, DataNU.toN_dd, DataNU.toN_γd] at hmd
    imod hmd $$ Hr Hsi' HJs Hown [Hdbk Hau]
      with ⟨%D', %o, %hΦ, Hidle, -, #Hsp', Hr⟩
    · iintro %Dx %hDx Hr Hdo Hslots
      rcases hdb3 with h0 | ⟨i, hi'⟩
      · icases snapCrash.snapTouch_crash (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' js (fun x hx => hDx x hx _)
          $$ Hr with ⟨%D4, -, Hr, Ht3⟩
        imod snapCrash.snapDirRawNA_fresh (atCtxD L') V' hV2 g.R (config.snapDirOf c.dd) js hnd $$ Hdo Hslots Ht3
          with Hna
        ihave Hraw := snapCrash.snapDirRaw_joinNA (hG := ⟨G, atCtxD L'⟩) g.R (config.snapDirOf c.dd) c.γsd img
          (fun _ => iprop(False)) $$ Hna Hau
        imodintro
        iexists D4, none
        isplitr; · ipureintro; intro D0 h; cases h
        isplitr
        · unfold dataSnapDbIdleHU; ileft; ipureintro
          exact ⟨by rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem]), eS]; exact h0, rfl⟩
        isplitl [Hraw]; · iexact Hraw
        isplitr; · iempintro
        iexact Hr
      have hent : V'.now.entry js go!"db" = some (.file i) := by rw [eS]; exact hi'
      have hi : i ∉ Dx := fun hm => hDx i hm go!"db" hent
      ihave Hdbk := dbKeepFSXU_keepFS (atCtxD L) x js hs n blank Dd K i hKx hKs hi' $$ Hdbk
      icases dbKeepFS_crashDU Q (atCtxD L) (atCtxD L') Dx true V' js (oneDbH i) n blank Dd K i
          (fun y e E hy => by simp [oneDbH] at hy) hent (oneDbH_valAfter js i K) hi
        $$ Hr Hdbk with ⟨Hdbl, Hr⟩
      have hDt : ∀ y ∈ i :: Dx, V'.now.entry js go!".touch" ≠ some (.file y) := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact file_ne_of_ne hw hent (.inr (by decide))
        · exact hDx y hy _
      icases snapCrash.snapTouch_crash (nec := nec) Q (atCtxD L) (atCtxD L') (i :: Dx) true V' js hDt
        $$ Hr with ⟨%D4, -, Hr, Ht3⟩
      imod snapCrash.snapDirRawNA_fresh (atCtxD L') V' hV2 g.R (config.snapDirOf c.dd) js hnd $$ Hdo Hslots Ht3
        with Hna
      ihave Hraw := snapCrash.snapDirRaw_joinNA (hG := ⟨G, atCtxD L'⟩) g.R (config.snapDirOf c.dd) c.γsd img
        (fun _ => iprop(False)) $$ Hna Hau
      imodintro
      iexists D4 ++ [i], oD
      isplitr; · ipureintro; exact hoΦ
      isplitl [Hdbl]
      · unfold dataSnapDbIdleHU; iright; iexists i
        isplitr; · ipureintro; rw [namesOf_cur_mem V' js _ _ (by simp [NameSet.Mem])]; exact hent
        rw [hoD]; iexact Hdbl
      isplitl [Hraw]; · iexact Hraw
      isplitr; · iempintro
      rw [show D4 ++ [i] ++ Dx = D4 ++ i :: Dx by simp]; iexact Hr
    imodintro
    iexists d.crashTo o
    isplitr; · ipureintro; exact dataCrashCU_crashTo hok hΦ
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
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDU c img L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDU c img L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDU at HR
  iunfold RestDUi at HR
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
  have hcr := dataIdleU_crash (GF := GF) Q L L' D true V' Js (c.toN R0) (img L) d.db hfs hV2 hw hJs hsd
    (snap.pathFits_snapDBPath hdf) hD
  simp only [DataNU.toN_R, DataNU.toN_dd] at hcr
  imod hcr $$ Hr Hsi Hsi' HJs Hos Hcp Hidle with ⟨%D', Hidle', Hcs, -⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hidle' := dataIdleU_img L' (c.toN R0) (img L) (img L') d.db $$ Himg Hidle'
  imodintro
  iunfold RestDU
  iunfold RestDUi
  isplitr; · ipureintro; exact hd
  iframe Hid'
  iexists R0
  iframe Hidle'
  iapply dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath Hcs


/-- (D6, the body's crash, by arms) **The store's representation at `d` crosses a crash** into the data directory
at rest at `L'` at an outcome `d'` of `dataCrashC`, with nothing pending, from the store's handles, half of the snapshot
removal counter's authority at 0 (refuting every removal fact of the snapshot directory's invariant) and the glue's
pieces. Arms: `first` (the dataDirs rows: `Robust.dataBody_crash_first`'s port; the spine arm `dataFirstLeftU`: the
½ claims' `touchAllU` give the probes' kinds, then `dataIdleU_crash3W` with the snapshot directory's invariant crossing
raw, `snapDir_crashRaw_at`), `opened` (`dataBody_crash_opened`: the record's crash), `moved` (`dataBody_crash_moved`:
the commit invariant's crash, `KBp` giving `bootStageB` of the backend left). (D3-16) At `b`, with `Finalize`'s
pending one-shot (`bFinU`), every backend left the frozen state does not hold is also a pre-`Create` image
(`dataCrashCU`; the `first` arms leave none). -/
theorem dataRestU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA) (b : Bool)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 2 -∗
      dataHU c img g -∗ dataRestU c img g d -∗ bFinU b g.γpf ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none ∧ dataAbsOkU d ∧ (b = true → dataCrashCU d d')⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hr #Hcr #Hsi' HJs #Hos Hcp Hlc #HH Hrest Hpfb
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Ha, %ph, Hb⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hc1, Hc2⟩
  cases ph
  case first =>
    imod dataFirstU_crash Q hQ L L' D Js V' c img g d hfs hdf hV2 hw hJs hD hok
      $$ Hr Hcr Hsi' HJs Hos Hcp Hc1 Hc2 HH Ha Hb with ⟨%d', ⟨%h1, %h2⟩, Hidle, Hcs⟩
    imodintro; iexists d'; iframe Hidle Hcs; ipureintro; exact ⟨dataCrashCU_C h1, h2, hok, fun _ => h1⟩
  case opened =>
    imod dataOpenedU_crash Q hQ L L' D Js V' c img g d b hfs hdf hV2 hw hJs hD hok
      $$ Hr Hcr Hsi' HJs Hos Hcp Hc1 Hc2 HH Ha Hb Hpfb with ⟨%d', ⟨%h1, %h2, %h3⟩, Hidle, Hcs⟩
    imodintro; iexists d'; iframe Hidle Hcs; ipureintro; exact ⟨h1, h2, hok, h3⟩
  case moved =>
    imod dataMovedU_crash Q hQ L L' D Js V' c img g d b hfs hdf hV2 hw hJs hD hok
      $$ Hr Hcr Hsi' HJs Hos Hcp Hc1 Hc2 HH Ha Hb Hpfb with ⟨%d', ⟨%h1, %h2, %h3⟩, Hidle, Hcs⟩
    imodintro; iexists d'; iframe Hidle Hcs; ipureintro; exact ⟨h1, h2, hok, h3⟩
  all_goals (isimp only [dataBodyU] at Hb; iexfalso; iexact Hb)

/-- **The data store's crash core, at `Finalize`'s stage `b`** (row D6, `dataU.crashCore`; D3-16: at `b`, with
`preFinU`, the crash relation before `Finalize`, `dataCrashCU`; I-B, I-F, I-S, I-N): the store's persistent part, its
pre-handover token (which closes the store's invariant on its crashed side), the client's share of the abstract state
at `dd`, the generation's crash, the crash glue's data input at the machine's roots (`dataInU`, `walU_crashGlue`'s
`dataIn`) and the request-id issue record's crash rest give the data directory at rest at `L'` at a crash outcome `d'`
(`dataCrashC`: images kept, no rename, every backend left a boot stage or `dd`'s). Two later credits: the handles'
registry (the snapshot directory's handle) and the snapshot directory's invariant. -/
theorem dataU_crashCoreB (b : Bool) (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataInvU c (img L) γd -∗ PreDU L γd -∗ dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      (if b then preFinU γd else iprop(emp)) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC dd d' ∧ (b = true → dataCrashCU dd d')⌝ ∗ RestDU c img L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hinv Hpre Hda Hlc #Hcr Hin Hic Hpf
  iunfold dataInvU at Hinv
  icases Hinv with ⟨%g, %hg, #Hs⟩
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hi, #HH, #Hid, %hne⟩
  iunfold PreDU at Hpre
  icases Hpre with ⟨%g', %hg', Htok⟩
  obtain rfl : g = g' := gnAt_agree hg hg'
  -- (D3-16) `Finalize`'s one-shot at this generation's `γpf`
  ihave Hpfb : bFinU b g.γpf $$ [Hpf]
  · cases b
    · unfold bFinU; simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
    · unfold bFinU; simp only [↓reduceIte]
      iunfold preFinU at Hpf
      icases Hpf with ⟨%g2, %hg2, Hpf⟩
      obtain rfl : g = g2 := gnAt_agree hg hg2
      iexact Hpf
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
  imod dataRestU_crash Q hQ L L' D Js V' c (img L) g dd b hfs hdf hV2 hw hJs hD $$ Hr Hcr Hsi' HJs Hos Hcp Hlc HH Hrest Hpfb
    with ⟨%d', ⟨%hcr, %hpend, %hok, %hcu⟩, Hidle', Hcs⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  -- `RestDU`'s pure part: the store's facts on `dd` and the crash relation
  imodintro
  iexists d'
  isplitr; · ipureintro; exact ⟨hcr, hcu⟩
  ihave Hidle' := dataIdleU_img L' (c.toN g.R) (img L) (img L') d'.db $$ Himg Hidle'
  iunfold RestDU
  iunfold RestDUi
  isplitr
  · ipureintro
    obtain ⟨hs, hr, hp, hb⟩ := hcr
    obtain ⟨hbo, hs0, -⟩ := hok
    refine ⟨hpend, by rw [hs]; exact hs0, hr, hp, fun D0 hD0 => ?_⟩
    rcases hb D0 (.inl hD0) with h | h
    · exact h
    · exact hbo D0 h
  iframe Hid'
  iexists g.R
  iframe Hidle'
  iapply dataRootU_of L' c g.R hRok $$ Hos Hab Hsi' Hpath Hcs

/-- **The data store's crash core** (row D6, `dataU.crashCore`; I-B, I-F, I-S, I-N; `crashR`'s): `dataU_crashCoreB` at
`false`: the crash outcome `d'` of `dataCrashC` (images kept, no rename, every backend left a boot stage or `dd`'s). -/
theorem dataU_crashCore (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataInvU c (img L) γd -∗ PreDU L γd -∗ dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC dd d'⌝ ∗ RestDU c img L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hinv Hpre Hda Hlc #Hcr Hin Hic
  imod dataU_crashCoreB false Q hQ L L' V' c img γd q dd R hfs hdf $$ Himg Hinv Hpre Hda Hlc Hcr Hin Hic [] with
    ⟨%d', ⟨%h, -⟩, Hr⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
  imodintro; iexists d'; iframe Hr; ipureintro; exact h

/-- (D3-16) **The data store's crash core before `Finalize`** (row D6, `crashU`'s; I-B, I-F, I-S, I-N):
`dataU_crashCoreB` at `true`, given `Finalize`'s pending one-shot (`preFinU`: `bootstrap.go:126` has not run): every
backend the crash leaves that `dd` does not hold is a boot stage and a pre-`Create` image (`dataCrashCU`). -/
theorem dataU_crashCoreU (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataInvU c (img L) γd -∗ PreDU L γd -∗ preFinU γd -∗ dataAbsU γd q dd -∗
      £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashCU dd d'⌝ ∗ RestDU c img L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hinv Hpre Hpf Hda Hlc #Hcr Hin Hic
  imod dataU_crashCoreB true Q hQ L L' V' c img γd q dd R hfs hdf $$ Himg Hinv Hpre Hda Hlc Hcr Hin Hic [Hpf] with
    ⟨%d', ⟨-, %h⟩, Hr⟩
  · simp only [↓reduceIte]; iexact Hpf
  imodintro; iexists d'; iframe Hr; ipureintro; exact h rfl
end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
