/- Lean-first (no Rocq counterpart).

**`TouchDirAll` over the born store: the probe window opened, stepped and closed on the representation, and the call
over an existing directory** (Data/K1 lead 20; I-F, I-B; ledger bb3dc552a2a, 2a7fc657596). `bootstrap.go:63-68`
(`TouchDirAll(cfg.DataDir)`, `TouchDirAll(cfg.MemberDir())`; `fileutil.go:36-45`'s probe `.touch`). The window is a
value of the `rest` arm (`BornPh.rest none (some (m, h, q, J, b))`, `DataBornProbe.lean`), synced with code through
the view's half:

* T1 (`bornRep_probeLendD`/`M`): at the view `rest none none` code takes half the level's claim, its probe leftover, a
  fraction `q` of the call permission at the data root's key and the level's path;
* T2 (`bornProbeLend`): the lender `TouchDirAll.spec` takes, one probe step at a time, the store's invariant opened
  inside the step (`osAUnc`, as `bornRmAU`), the store's half moved to the step's claim (`bornRep_focusG`);
* T3 (`bornRep_closeG`): code's half, leftover and fraction back, the view at `rest none none`.

`dataBornTouchData_wp`: `TouchDirAll(cfg.DataDir)` from `CodeDB` (the data directory always exists in the rest arm).
The member directory's call (`TouchDirAll(cfg.MemberDir())`) needs the missing directory's `mkdir` window (ledger
2a7fc657596) besides the existing one's (`restCB_probeLendM`): `dataBornTouchMember_wp` (`DataBornFDB.lean`, over
`DataBornMk.lean`'s window steps).

Defs tier: lemmas and the triples over the store's parts; no proof of a Go function's `wp_proof`. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornProbe
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A step of the rest arm's window on the representation** (I-B): a step of `restCB`'s window value `p → p' h'`
(the store's part `A` lent, back at any `h'` that `Ok` admits with `B h'`) is one on the representation, the view's
half moving with it. -/
theorem bornRep_focusG (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW)
    (A : IProp GF) (B : NamesH → IProp GF) (Ok : NamesH → Prop) (p' : NamesH → Option ProbeW) {k : Option LinkW}
    (hF : ∀ n d, restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k ⊢
      A ∗ ∀ h', ⌜Ok h'⌝ -∗ B h' -∗ restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d (p' h') k) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p k) ⊢
      A ∗ ∀ h', ⌜Ok h'⌝ -∗ B h' ==∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v (p' h') k) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  icases hF n d $$ Hc with ⟨Ha, Hk⟩
  iframe Ha
  iintro %h' %hok Hb'
  ihave Hc := Hk $$ %h' %hok Hb'
  imod ghostVar_update_halves (BornPh.rest v (p' h') k) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest v (p' h') k)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hw

/-- **The rest arm's window closed on the representation** (I-B): a close of `restCB`'s window `p → p'`, given code's
part `X`, is one on the representation. -/
theorem bornRep_closeG (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (v : Option (Ino × NamesH × NamesH)) (p p' : Option ProbeW)
    (X : IProp GF) {k k' : Option LinkW}
    (hC : ∀ n d, restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k ∗ X ⊢
      restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p' k') :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p k) ∗ X ⊢ |==>
      (dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p' k')) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, Hx⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  ihave Hc := hC n d $$ [Hc Hx]
  · iframe Hc Hx
  imod ghostVar_update_halves (BornPh.rest v p' k') g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest v p' k')
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hw

/-- **T1 on the representation, the data directory** (I-B, I-F): at the view `rest none none` code takes half the data
directory's claim, its probe leftover, a fraction `q` of the call permission at the data root's key and the root's path;
the view at `rest none (some (false, hd, q, jd, b))`. -/
theorem bornRep_probeLendD (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ⊢ |==>
      ∃ (R : Roots) (jd : Ino) (hd : NamesH) (b : Bool) (q : Qp), ⌜(c.dd, jd) ∈ R⌝ ∗ Robust.dataPin g.γR R ∗
        osPathS (L := Robust.atCtxD L) R c.dd DFrac.discard jd ∗
        osNames (L := Robust.atCtxD L) jd (probeN go!"member" b) (DFrac.own (1 : Qp).half) hd ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (hd.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗
        dataRepB c eqD L g γd γf WLb ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (false, hd, q, jd, b))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  icases restCB_probeLendD c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d $$ Hc
    with ⟨%R, %jd, %hd, %b, %q, %hr, #HpR, #HpD, Hh, Ht, Hq, Hc⟩
  imod ghostVar_update_halves (BornPh.rest none (some (false, hd, q, jd, b))) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iexists R, jd, hd, b, q
  iframe HpR HpD Hh Ht Hq Hv
  isplitr; · ipureintro; exact hr
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest none (some (false, hd, q, jd, b)))
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hw

/-- (Data/K1 lead 25, ledger "the mkdir window", addendum 3) **T1 on the representation, the member directory**: at the
view `rest none none`, either the member directory is missing and code takes the `mkdir`'s window (half the data
directory's `.only [member]` claim, naming nothing, half the root's path and the root's whole call permission; the
view at `rest none none (some (false, none))`), or it exists and code takes its probe window (`restCB_probeLendM`'s right
disjunct; the view at `rest none (some (true, hm, q, jm, b))`). -/
theorem bornRep_probeLendM (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (R' : Roots) {Em : CoPset} (hE : ↑osShN ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ osSharedInv (L := Robust.atCtxD L) R' -∗ Robust.dataPin g.γR R' -∗
      dataRepB c eqD L g γd γf WLb -∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ={Em}=∗
      (∃ (jd : Ino) (h1 : NamesH), ⌜(c.dd, jd) ∈ R' ∧ RootsOk R' ∧ h1.cur !! go!"member" = none ∧
          linkPend jd go!"member" none h1⌝ ∗
        osPathS (L := Robust.atCtxD L) R' c.dd (DFrac.own (1 : Qp).half) jd ∗
        osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) 1 ∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (false, none)))) ∨
      ∃ (R : Roots) (jd jm : Ino) (hm : NamesH) (b : Bool) (q : Qp), ⌜(c.dd, jd) ∈ R ∧ RootsOk R⌝ ∗
        Robust.dataPin g.γR R ∗
        osPathS (L := Robust.atCtxD L) R c.dd DFrac.discard jd ∗
        osPathS (L := Robust.atCtxD L) R (child c.dd go!"member") DFrac.discard jm ∗
        osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) jd [go!"member"] jm ∗
        osNames (L := Robust.atCtxD L) jm (probeN go!"snap" b) (DFrac.own (1 : Qp).half) hm ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (hm.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (true, hm, q, jm, b))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hsi #HpR' Hrep Hv
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  imod restCB_probeLendM c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d R' hE $$ Hsi HpR' Hc
    with (⟨%jd, %h1, %hf, Hp, Hh, Hq, Hc⟩ | ⟨%R, %jd, %jm, %hm, %b, %q, %hr, #HpR, #HpD, #HpM, #HsM, Hh, Ht, Hq, Hc⟩)
  · imod ghostVar_update_halves (BornPh.rest none none (some (false, none))) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imodintro
    ileft
    iexists jd, h1
    iframe Hp Hh Hq Hv
    isplitr; · ipureintro; exact hf
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest none none (some (false, none)))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hc Hw
  · imod ghostVar_update_halves (BornPh.rest none (some (true, hm, q, jm, b))) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imodintro
    iright
    iexists R, jd, jm, hm, b, q
    iframe HpR HpD HpM HsM Hh Ht Hq Hv
    isplitr; · ipureintro; exact hr
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest none (some (true, hm, q, jm, b)))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hc Hw

/-- **The probe's lender, from the born store** (T2; I-B, I-F): code's half of the view at the window
`rest none (some (m, h, q, J, b))` is `TouchDirAll.spec`'s lender state of the level's other half: each probe step
opens the store's invariant inside the step (`osAuMask`) and moves the store's half to the step's claim
(`bornRep_focusG` at the level's step `hF`). -/
theorem bornProbeLend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (m : Bool) (child : GoString) (q : Qp) (J : Ino) (b : Bool)
    {k : Option LinkW}
    (hF : ∀ n d h, restCB c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d (some (m, h, q, J, b)) k ⊢
      osNames (L := Robust.atCtxD L) J (probeN child b) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk J h h'⌝ -∗
        osNames (L := Robust.atCtxD L) J (probeN child b) (DFrac.own (1 : Qp).half) h' -∗
        restCB c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d (some (m, h', q, J, b)) k) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataStoreB c img eqD L g γd γf WLb ⊢
      osNamesLend J (probeN child b) (1 : Qp).half (touchOk J)
        (fun h => ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (m, h, q, J, b)) k)) := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit Hv
  iapply osAUnc_coiter _ _ _ (ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (m, h, q, J, b)) k)) osAuMask
    $$ [] [Hv]
  rotate_left
  · iexact Hv
  iintro !> Hv
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases bornRep_focusG c eqD L g γd γf WLb none (some (m, h, q, J, b)) _
    (fun h' => osNames (L := Robust.atCtxD L) J (probeN child b) (DFrac.own (1 : Qp).half) h') (touchOk J h)
    (fun h' => some (m, h', q, J, b)) (fun n d => hF n d h) $$ [Hrep Hv] with ⟨Hh, Hk⟩
  · iframe Hrep Hv
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitl [Hh]
  · iexact Hh
  isplitl [Hnc]
  · iexact Hnc
  isplit
  · iintro Hh
    imod Hclose with -
    have hid : touchOk J h h := .inl rfl
    imod Hk $$ %h %hid Hh with ⟨Hrep, Hv⟩
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iexact Hv
  · iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod Hclose with -
    imod Hk $$ %(hn o) %hok Hn with ⟨Hrep, Hv⟩
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    try dsimp only
    iframe Hv Hβ'

end rep

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `dataBornTouchData_wp_g` for any predicate of the error (p2-su-err). -/
theorem dataBornTouchData_wp_gErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.specErr E (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (g : DataGB) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨ ⌜err = GoInterface.nil⌝) }} := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, Hv⟩ HΦ
  ihave #Hh := dataStoreB_hand c img eqD L g γd γf WLb $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  obtain ⟨-, -, hfit⟩ := hst
  have hlen : c.dd.length < 2 ^ 60 := by have := hfit.1; omega
  -- T1: the window opened, off the store at the view `rest none none`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_probeLendD c eqD L g γd γf WLb $$ [Hrep Hv]
    with ⟨%R, %jd, %hd, %b, %q, %hr, #HpR, #HpD, Hh, Ht, Hq, Hrep, Hv⟩
  · iframe Hrep Hv
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  icases dataPin_agreeB g.γR R' R $$ HpR' HpR with %eR
  subst eR
  ihave #HL := bornProbeLend c img eqD L g γd γf WLb false go!"member" q jd b
    (fun n d h => restCB_probeFocusD c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d h q jd b) $$ Hs
  imod (osLogLb_0 (L := Robust.atCtxD L)) with #Hlb0
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  have hT1 := hT cfg.Logger' R' c.dd (.dir jd 0) DFrac.discard q (probeN go!"member" b) (1 : Qp).half (1 : Qp).half
    hd (fun h => ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (false, h, q, jd, b)))) (fun _ _ => iprop(True))
    hlen (Qp.half_add_half 1) (probeN_touch _ b (by decide))
  simp only [TouchAt.ino, TouchAt.base] at hT1
  rw [← hdd]
  wp_apply hT1 $$ [Hq Hh Ht Hv] as %terr ⟨#Hfe, -, Hq, %h', Hh, Hv, Ht', %hpo, -⟩
  · iframe Hq Hh Ht Hv
    iframe #
  -- T3: the window closed at the probe's claim
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_closeG (k := none) (k' := none) c eqD L g γd γf WLb none (some (false, h', q, jd, b)) none
    iprop(Robust.dataPin g.γR R' ∗
      osNames (L := Robust.atCtxD L) jd (probeN go!"member" b) (DFrac.own (1 : Qp).half) h' ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h'.cur !! go!".touch") ∗
      osCallPerm (L := Robust.atCtxD L) (callKey R' c.dd) q)
    (fun n d => by
      iintro ⟨Hc, Hx⟩
      iapply restCB_probeCloseD c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d h' q jd b R' $$
        [Hc Hx]
      icases Hx with ⟨H1, H2, H3, H4⟩
      iframe Hc H1 H2 H3 H4) $$ [Hrep Hv Hh Ht' Hq] with ⟨Hrep, Hv⟩
  · iframe Hrep Hv Hh Ht' Hq HpR
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  iframe Hnc
  iapply HΦ
  iframe Hv
  cases terr with
  | ok e =>
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply errOrNil_ne E _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    iright; ipureintro; rfl

/-- **`TouchDirAll(cfg.DataDir)` over the born store at rest** (I-F, I-B; `bootstrap.go:63`; `dataR.touchDir.spec`'s
`.data` case at `R.CodeD = CodeDB`): from code's handle (the view at `rest none none`), the data directory (which the rest
arm always has) probed under the window (T1 `bornRep_probeLendD`, T2 `bornProbeLend`, T3 `bornRep_closeG` with
`restCB_probeCloseD`), over `TouchDirAll.spec`'s `.dir` case (`hT`); the handle back, and an error (printable) or
`nil`. -/
theorem dataBornTouchData_wp_g (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (g : DataGB) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ ⌜err = GoInterface.nil⌝) }} :=
  dataBornTouchData_wp_gErr (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fmtErrorOk) L hT c img eqD γd γf WLb cfg hdd g

/-- `dataBornTouchData_wp` for any predicate of the error (p2-su-err). -/
theorem dataBornTouchData_wpErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.specErr E (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        CodeDB c img eqD L γd γf WLb }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; CodeDB c img eqD L γd γf WLb ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨ ⌜err = GoInterface.nil⌝) }} := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hc⟩ HΦ
  iunfold CodeDB at Hc
  icases Hc with ⟨%g, #Hs, Hv, Hpc⟩
  wp_apply (dataBornTouchData_wp_gErr E L hT c img eqD γd γf WLb cfg hdd g) $$ [Hv] as %err ⟨Hv, Herr⟩
  · try iframe Hpkg Hz
    try iframe #
    iexact Hv
  iapply HΦ
  iframe Herr
  iunfold CodeDB; iexists g; iframe Hs Hv Hpc

theorem dataBornTouchData_wp (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        CodeDB c img eqD L γd γf WLb }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; CodeDB c img eqD L γd γf WLb ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ ⌜err = GoInterface.nil⌝) }} :=
  dataBornTouchData_wpErr (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fmtErrorOk) L hT c img eqD γd γf WLb cfg hdd


/-- `dataBornTouchData_wpC` for any predicate of the error (p2-su-err). -/
theorem dataBornTouchData_wpCErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.specErr E (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        CodeDBc c img eqD L γd γf WLb }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; CodeDBc c img eqD L γd γf WLb ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨ ⌜err = GoInterface.nil⌝) }} := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hc⟩ HΦ
  icases CodeDBc_split c img eqD L γd γf WLb $$ Hc with ⟨Hc, Hback⟩
  wp_apply (dataBornTouchData_wpErr E L hT c img eqD γd γf WLb cfg hdd) $$ [Hc] as %err ⟨Hc, Herr⟩
  · try iframe Hpkg Hz
    try iframe #
    iexact Hc
  iapply HΦ
  iframe Herr
  iapply Hback $$ Hc

/-- **`TouchDirAll(cfg.DataDir)` at the restart's handle** (`CodeDBc`, ledger "The restart's code handle carries
`bootClosed`"): `dataBornTouchData_wp` on the `CodeDB` it lends (`CodeDBc_split`). -/
theorem dataBornTouchData_wpC (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        CodeDBc c img eqD L γd γf WLb }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; CodeDBc c img eqD L γd γf WLb ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ ⌜err = GoInterface.nil⌝) }} :=
  dataBornTouchData_wpCErr (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; fmtErrorOk) L hT c img eqD γd γf WLb cfg hdd

end wp

end Skel
end etcd_dist
end EtcdGrove
end Perennial
