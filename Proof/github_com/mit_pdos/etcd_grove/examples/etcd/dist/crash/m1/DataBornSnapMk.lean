/- Lean-first (no Rocq counterpart).

**The snapshot directory's `mkdir` window on the born store** (Data/K1 lead 31; I-F, I-B; ledger "the snap link window",
"the pending link's facts hold at the crashes the level's own facts hold"). `bootstrapSnapshot`'s first start
(`bootstrap.go:215`, `TouchDirAll(cfg.SnapDir())`, `bootstrapSnapshot.specAt`'s `.lent` mode) makes `member/snap` with
`os.Mkdir` and probes it. The store's steps, at the snap level (the member directory's `snap` link pending,
`K = some (true, ow)`):

* the open (`restCB_snapOpen`): from the rest arm without a snapshot directory, the member level's claim split off
  `snap` (half the link claim the store's, half code's), a quarter of the data level's kept `member` link lent as the
  member directory's path, the root's whole call permission lent (at the member directory's key, `osCallPerm_child`,
`bootstrapSnapshot`'s `.lent` pre);
* the `mkdir` (`restCB_mkFocusS`, the lender `bornMkLendS` at `¾`): the new directory, when made, a value of the
  window (`ow = some (J, hJ)`), its half claim the store's row (`orow (linkNew K) …`);
* the new directory's probe (`restCB_snapProbeFocus`, in `bornMkLendS`'s probe lender): the row's claim and the
  window's value step together.

The rows, lender states and root rights differ from the member level's (`DataBornMk.lean`); what is level-generic
(`linkPend_mk`, `lvlFactK_new`, `lvlRow_wk`) is shared.

Defs tier: lemmas; no proof of a Go function's `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section pure
variable [GooseExts]

/-- A probe step keeps every name but the probe's. -/
theorem touchOk_cur {J : Ino} {h h' : NamesH} (hok : touchOk J h h') (b : GoString) (hb : b ≠ go!".touch") :
    h'.cur !! b = h.cur !! b := by
  rcases hok with rfl | ⟨x, e, c, rfl, -, -, hw, hc, -⟩
  · rfl
  · exact hc b (fun hwb => hb (hw b hwb))

end pure

section restS
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-F; Data/K1 lead 31) **The member directory is `jm`** (persistent): the data directory `jd`, a root of the roots
pinned at `γR`, names `member` durably, at `jm` (`memberMadeB` at a known directory). Code's lender states carry it, so
that the store's member level agrees with the directory code names (`memberAtB_agree`). -/
def memberAtB (c : DataNU) (L : GooseLocalGS GF) (γR : GName) (jm : Ino) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (jd : Ino), Robust.dataPin γR R ∗ ⌜(c.dd, jd) ∈ R⌝ ∗
    osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member"] jm)

instance memberAtB_persistent (c : DataNU) (L : GooseLocalGS GF) (γR : GName) (jm : Ino) :
    Persistent (memberAtB c L γR jm) := by
  unfold memberAtB; infer_instance

/-- Two durable `member` links of the same data directory name the same member directory. -/
theorem memberAtB_agree (c : DataNU) (L : GooseLocalGS GF) (γR : GName) (R : Roots) (hR : RootsOk R) (jd jm jm' : Ino)
    (hr : (c.dd, jd) ∈ R) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    Robust.dataPin γR R ∗ osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member"] jm' ∗ memberAtB c L γR jm ⊢ ⌜jm = jm'⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#HpR, #Hs1, #Hm⟩
  iunfold memberAtB at Hm
  icases Hm with ⟨%R2, %jd2, #HpR2, %hr2, #Hs2⟩
  ihave %eR := dataPin_agreeB γR R R2 $$ HpR HpR2
  subst eR
  obtain rfl := roots_root_unique R hR c.dd jd jd2 hr hr2
  isimp only [osSpineDur_cons, osSpineDur_nil] at Hs1 Hs2
  icases Hs1 with ⟨%h1, %J1, #Hn1, %hJ1, -, %e1⟩
  icases Hs2 with ⟨%h2, %J2, #Hn2, %hJ2, -, %e2⟩
  ihave %eh := osNames_agree (L := atCtxD L) jd (.only [go!"member"]) _ _ h1 h2 $$ Hn1 Hn2
  subst eh
  rw [hJ1] at hJ2
  cases hJ2
  ipureintro
  exact e2.symm.trans e1

/-- The data root's rights at equal window values. -/
theorem dataRootCBw_wk (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (os : Option (Ino × NamesH))
    (q q' : Option Qp) (pk pk' : Bool) (e : q = q') (e' : pk = pk') :
    dataRootCBw c L R os q pk ⊢ dataRootCBw c L R os q' pk' := by
  subst e e'; exact .rfl

/-- (I-F; Data/K1 lead 31) **The new directory of a `mkdir`'s outcome**, the snap window's value. -/
@[reducible] def mkS : MkO → Option (Ino × NamesH)
  | none => none
  | some (_, _, J, hJ) => some (J, hJ)

/-- (I-F; Data/K1 lead 31) **What the store takes back at the snap level's `mkdir` outcome**: `mkBk` at the member
directory's `snap` link (its half of the link claim, and at a new directory its half of the new claim with `mkNew`'s
facts). -/
def mkBkS (L : GooseLocalGS GF) (jm : Ino) (h : NamesH) : MkO → IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  fun
  | none => osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h
  | some (x, s, J, hJ) => iprop(⌜hJ.cur = ∅ ∧ ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none⌝ ∗
      osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half)
        (mkNames jm go!"snap" h (some (x, s, J))) ∗
      osNames (L := atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) hJ)

/-- (I-F; Data/K1 lead 31, ledger "the snap link window" item 5) **The snap window opened** (`none → some (true,
none)`): with the member directory made (`memberMadeB`) and no snapshot directory, the member level's whole claim is
split off `snap`, the store keeping half the link claim and code taking the other half (naming nothing); the data
level's kept `member` link goes `½ → ¼`, the other quarter code's path to the member directory (`osPathS_root`,
`osPathS_child`); the root's whole call permission is lent. With a snapshot directory (an earlier attempt's) nothing
is opened: the window covers `os = none` only (ledger "the member path's fraction", scope). -/
theorem restCB_snapOpen (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (g : DataGB) (γM : GName)
    (d : DA) (R' : Roots) {Em : CoPset} (hE : ↑osShN ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ osSharedInv (L := atCtxD L) R' -∗ Robust.dataPin g.γR R' -∗ memberMadeB c L g -∗
      restCB c eqD o W Rm L g.γR γM d ={Em}=∗
      (∃ (jm : Ino) (h1 : NamesH), ⌜RootsOk R' ∧ filepath.CleanAbs c.dd ∧ h1.cur !! go!"snap" = none ∧
          restrictN (.only [go!"snap"]) h1.cur = h1.cur⌝ ∗
        memberAtB c L g.γR jm ∗
        osPathS (L := atCtxD L) R' (child c.dd go!"member") (DFrac.own (1 : Qp).half.half) jm ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h1 ∗
        osCallPerm (L := atCtxD L) (callKey R' (child c.dd go!"member")) 1 ∗
        restCB c eqD o W Rm L g.γR γM d none (some (true, none))) ∨
      (∃ (J : Ino) (h : NamesH) (qc : Qp), osCallPerm (L := atCtxD L) (callKey R' c.dd) qc ∗ snapTouchOwn h ∗
        restCB c eqD o W Rm L g.γR γM d none none (some (J, h))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hsi #HpR' #Hmm H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB g.γR R' R $$ HpR' HpR
  subst eR
  iunfold dataRootCBw at Hroot
  icases Hroot with ⟨%jd0, Hp, Hc⟩
  icases osPathS_rootsOkB L R' c.dd _ jd0 $$ Hp with ⟨Hp, %hR⟩
  imod memberMadeB_lvl c L g R' hR jd hf.1 hd om _ _ hE $$ Hsi HpR' Hmm Hl0 with ⟨%hom, Hl0⟩
  rcases om with _ | ⟨jm, hm⟩
  · exact absurd rfl hom
  rcases os with _ | s
  rotate_left
  · -------------------------------------------------- a snapshot directory: its raw row pinned
    imodintro
    iright
    isimp only [orow_some] at Hos
    icases Hos with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
    icases snapCrash.snapDirRawM_pin R' (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm M E $$ Hraw
      with ⟨%J, %h, Hraw, Ht⟩
    iunfold snapCallCB at Hsc
    icases Hsc with ⟨%hsc, %qc, Hqc⟩
    have hcl := cleanAbsPath_of_rootFormB ((hR.2.2 _ hf.1).1)
    have hck := callKey_snapDirOfU R' c.dd jd hR hf.1 hcl
    irevert Hqc
    rw [← Qp.half_add_half qc]
    iintro Hqc
    icases (Fs.osCallPerm_split (L := atCtxD L) _ qc.half qc.half).1 $$ Hqc with ⟨Hq1, Hq2⟩
    iexists J, h, qc.half
    have hck' : callKey (c.toN R').R (config.snapDirOf (c.toN R').dd) = callKey R' c.dd := hck
    rw [← hck']
    isplitl [Hq2]; · iexact Hq2
    iframe Ht
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R', jd, hd, some (jm, hm), some s, M, E
    isplitr; · ipureintro; exact hf
    iframe HpR HpM Hl0 Hl1
    isplitl [Hq1 Hdbn Hdbr Hraw]
    · isimp only [orow_some]
      iexists u, nl
      iframe Hcl Hsp Hdbn Hdbr
      isplitr; · ipureintro; exact hW
      isplitl [Hq1]
      · iunfold snapCallCB
        isplitr; · ipureintro; exact hsc
        iexists qc.half; iexact Hq1
      iexact Hraw
    iunfold dataRootCBw
    iexists jd0; iframe Hp Hc
  -------------------------------------------------- no snapshot directory: the window opened
  isimp only [probeAt_none, linkAt_none, memberKq_none_none, lvlRow_some] at Hl0
  icases Hl0 with ⟨%hown, Hcd, Ht, #Hsp, #Hcp, Hk⟩
  isimp only [linkKeep, orow_some, linkAt_none, Bool.false_eq_true, ↓reduceIte] at Hk
  icases Hk with ⟨%hl, %hlc, Hk⟩
  have hfr := osNames_frac (L := atCtxD L) jd (.only [go!"member"]) (1 : Qp).half.half (1 : Qp).half.half hl
  rw [Qp.half_add_half] at hfr
  icases hfr.1 $$ Hk with ⟨Hk1, Hk2⟩
  imod Fs.osPathS_root (L := atCtxD L) R' c.dd jd (DFrac.own (1 : Qp).half.half) hf.1 hE $$ Hsi with Hpq
  ihave HpM := Fs.osPathS_child (L := atCtxD L) R' c.dd go!"member" (DFrac.own (1 : Qp).half.half) jd jm hl
    nameOk_memberB hlc $$ Hpq Hk1
  ihave Hk2 := linkKeep_intro L jd go!"member" (kq := memberKq none (some (true, none))) (q := (1 : Qp).half.half)
    rfl (jm, hm) hl hlc $$ Hk2
  isimp only [orow_some, snapOf_none, snapGc_none, probeAt_none, linkAt_none, lvlRow_none] at Hl1
  icases Hl1 with ⟨⟨-, %hmn⟩, Hcm, Htm, -⟩
  have hct : go!"snap" ≠ go!".touch" := by decide
  have hb : (NameSet.except ([] : List GoString)).inter [go!"snap"] = .only [go!"snap"] := by
    simp [NameSet.inter]
  have hb2 : (NameSet.except ([] : List GoString)).diff [go!"snap"] = .except [go!"snap"] := rfl
  have hsp := osNames_split (L := atCtxD L) R' jm (.except []) [go!"snap"] hm hE
  rw [hb, hb2] at hsp
  imod hsp $$ Hsi Hcm with ⟨H1, H2⟩
  icases (osNames_halvesB L jm (.only [go!"snap"]) _).1 $$ H1 with ⟨H1a, H1b⟩
  have hmem : (NameSet.only [go!"snap"]).Mem go!"snap" := by simp [NameSet.Mem]
  have h1m : (hm.restrict jm (.only [go!"snap"])).cur !! go!"snap" = none := by
    show restrictN (.only [go!"snap"]) hm.cur !! go!"snap" = none
    rw [restrictN_lookup _ _ _ hmem]; exact hmn
  have hrs : restrictN (.only [go!"snap"]) (hm.restrict jm (.only [go!"snap"])).cur =
      (hm.restrict jm (.only [go!"snap"])).cur := restrictN_restrictN _ _ _ (fun _ h => h)
  have hlp : linkPend jm go!"snap" none (hm.restrict jm (.only [go!"snap"])) (lvlFactK jm hm go!"snap") := by
    refine ⟨h1m, fun K hK => .inl ?_, hrs⟩
    rw [NamesH.valAfter_restrict hm jm _ K _ hmem, hK.1 _ hct]; exact hmn
  isimp only [orow_none, rootPermW] at Hc
  icases Fs.osCallPerm_child (L := atCtxD L) R' c.dd go!"member" _ jd0 1 $$ Hp Hc with ⟨Hp, Hc⟩
  icases osPathS_cleanAbsB L R' c.dd _ jd0 $$ Hp with ⟨Hp, %hclA⟩
  imodintro
  ileft
  iexists jm, hm.restrict jm (.only [go!"snap"])
  iframe HpM H1a Hc
  isplitr; · ipureintro; exact ⟨hR, hclA, h1m, hrs⟩
  isplitr
  · iunfold memberAtB; iexists R', jd; iframe HpR' Hsp; ipureintro; exact hf.1
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R', jd, hd, some (jm, hm), none, M, E
  isplitr
  · ipureintro
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun _ h => (by cases h), fun h => (by cases h),
      fun _ => ⟨rfl, by simp, rfl⟩⟩
  iframe HpR HpM Hos
  isplitl [Hcd Ht Hk2]
  · iapply lvlRow_wk L jd hd go!"member" (some (jm, hm)) false (probeAt none false) false
      (linkAt (some (true, none)) false) rfl rfl
    rw [lvlRow_some]
    iframe Hcd Ht Hsp Hcp Hk2
    ipureintro; exact hown
  isplitl [H2 Htm H1b]
  · isimp only [orow_some]
    iapply lvlRow_wk L jm hm go!"snap" (snapOf none (some (true, none))) false (probeAt none true) true
      (linkAt (some (true, none)) true) rfl rfl
    rw [lvlRow_pend]
    iframe H2 Htm
    isplitr; · ipureintro; exact ⟨trivial, fun _ => hmn⟩
    iexists hm.restrict jm (.only [go!"snap"])
    iframe H1b
    ipureintro; exact ⟨hlp, linkFacts_onone _ _ _ _⟩
  iunfold dataRootCBw
  iexists jd0
  rw [show linkAt (some (true, (none : Option (Ino × NamesH)))) false = linkAt none false from rfl]
  iframe Hp
  isimp only [orow_none, rootPermW]
  ileft; ipureintro; first | rfl | trivial

/-- (I-F; Data/K1 lead 31, ledger "the snap link window" items 3-5) **The `mkdir` of `snap` on the rest arm's snap
window** (`K = some (true, none)`): against code's quarter of the member directory's link claim at `h` (naming no
`snap`), with the member directory `jm` (`memberAtB`), the store's half is at `h` too; the store lends it, and takes
back `mkBkS`'s at the outcome: nothing made, the window as it was; `snap` made at `J`, the pending link naming it
(`linkPend_mk` at the member level's guard, the new level's facts by `lvlFactK_new`) and the new directory the window's
value, its half claim the store's row (naming no `db`). -/
theorem restCB_mkFocusS (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (jm : Ino) (h : NamesH) (hn : h.cur !! go!"snap" = none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d none (some (true, none)) ∗ memberAtB c L γR jm ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h ⊢
      (osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h) ∗
      ∀ t : MkO, mkBkS L jm h t -∗ restCB c eqD o W Rm L γR γM d none (some (true, mkS t)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨H, #Hma, Hq⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  obtain ⟨rfl, hom, -⟩ := hf.2.2.2.2.2.2 rfl
  rcases om with _ | ⟨jm', hm⟩
  · exact absurd rfl hom
  -- the member directory is code's `jm`
  iunfold dataRootCBw at Hroot
  icases Hroot with ⟨%jd0, Hp, Hc⟩
  icases osPathS_rootsOkB L R c.dd _ jd0 $$ Hp with ⟨Hp, %hR⟩
  ihave Hl0 := lvlRow_wk L jd hd go!"member" (some (jm', hm)) (probeAt none false) false
    (linkAt (some (true, none)) false) false rfl rfl $$ Hl0
  icases lvlRow_spine L jd hd go!"member" (jm', hm) false $$ Hl0 with ⟨Hl0, #HsM⟩
  ihave %ejm := memberAtB_agree c L γR R hR jd jm jm' hf.1 $$ [HpR HsM Hma]
  · iframe HpR HsM Hma
  subst ejm
  have e1 : linkAt (some (true, (none : Option (Ino × NamesH)))) true = true := rfl
  isimp only [orow_some, e1, probeAt_none, snapOf_none_true, snapGc_true, lvlRow_pend] at Hl1
  icases Hl1 with ⟨%hp1, Hcm, Htm, %h1, %hl1, Hc1⟩
  ihave %e := osNames_agree (L := atCtxD L) jm (.only [go!"snap"]) _ _ h1 h $$ Hc1 Hq
  have e' := e.symm
  subst e'
  isplitl [Hc1 Hq]; · iframe Hc1 Hq
  iintro %t Hb
  have hmem : (NameSet.only [go!"snap"]).Mem go!"snap" := by simp [NameSet.Mem]
  rcases t with _ | ⟨x, s, J, hJ⟩
  · -------------------------------------------------- nothing made: the window as it was
    simp only [mkBkS, mkS]
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, some (jm, hm), none, M, E
    isplitr; · ipureintro; exact hf
    iframe HpR HpM Hos
    isplitl [Hl0]
    · iapply lvlRow_wk L jd hd go!"member" (some (jm, hm)) false (probeAt none false) false
        (linkAt (some (true, none)) false) rfl rfl $$ Hl0
    isplitl [Hcm Htm Hb]
    · isimp only [orow_some]
      iapply lvlRow_wk L jm hm go!"snap" (snapOf none (some (true, none))) false (probeAt none true) true
        (linkAt (some (true, none)) true) rfl rfl
      rw [lvlRow_pend]
      iframe Hcm Htm
      isplitr; · ipureintro; exact ⟨hp1.1, fun _ => hp1.2 trivial⟩
      iexists h
      iframe Hb
      ipureintro; exact hl1
    iapply dataRootCBw_wk c L R none (winQ none (some (true, none))) _ (linkAt (some (true, none)) false) _ rfl rfl
    iunfold dataRootCBw
    iexists jd0; iframe Hp Hc
  · -------------------------------------------------- `snap` made at `J`
    simp only [mkBkS, mkS]
    icases Hb with ⟨%hJf, Hl, HJ⟩
    obtain ⟨hJcur, hJv⟩ := hJf
    have hc : (<[go!"snap" := Node.dir J]> h.cur) !! go!"snap" = some (.dir (J, hJ).1) :=
      GMap.lookup_insert _ _ _
    have hcr : restrictN (.only [go!"snap"]) (<[go!"snap" := Node.dir J]> h.cur) =
        <[go!"snap" := Node.dir J]> h.cur := restrictN_insert_self _ hl1.1.2.2 hmem
    have hmk := linkPend_mk (o := (J, hJ)) (x := x) (s := s) hl1.1 hc hcr
    have hdb : hJ.cur !! go!"db" = none := by rw [hJcur]; rfl
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, some (jm, hm), none, M, E
    isplitr
    · ipureintro
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun _ h => (by cases h), fun h => (by cases h),
        fun _ => ⟨rfl, by simp, rfl⟩⟩
    iframe HpR HpM
    isplitl [Hl0]
    · iapply lvlRow_wk L jd hd go!"member" (some (jm, hm)) false (probeAt none false) false
        (linkAt (some (true, some (J, hJ))) false) rfl rfl $$ Hl0
    isplitl [Hcm Htm Hl]
    · isimp only [orow_some]
      iapply lvlRow_wk L jm hm go!"snap" (snapOf none (some (true, some (J, hJ)))) false (probeAt none true) true
        (linkAt (some (true, some (J, hJ))) true) rfl rfl
      rw [lvlRow_pend]
      iframe Hcm Htm
      isplitr; · ipureintro; exact ⟨trivial, fun h => by cases h⟩
      iexists mkNames jm go!"snap" h (some (x, s, J))
      iframe Hl
      ipureintro
      refine ⟨hmk.1, fun g y e2 e3 K hG hK => ?_⟩
      cases e2; cases e3
      exact lvlFactK_new go!"db" hJcur hJv (hmk.2 K hG hK)
    isplitl [Hos HJ]
    · isimp only [orow_none] at Hos
      icases Hos with ⟨%hME, Ha, -⟩
      isimp only [orow_none, linkNew_true, orow_some]
      iframe Ha HJ
      ipureintro; exact ⟨hME, hdb⟩
    iapply dataRootCBw_wk c L R none (winQ none (some (true, none))) _ (linkAt (some (true, none)) false) _ rfl rfl
    iunfold dataRootCBw
    iexists jd0; iframe Hp Hc

/-- (I-F; Data/K1 lead 31, ledger "the snap link window" item 5) **A probe step in the new snapshot directory** (the
lender's body of `bornMkLendS`'s probe): the store's half of the new directory's claim, in the window's row, steps
with the window's value; the pending link's facts of the new level step with it (`lvlFactK_step`), and the row still
names no `db` (a probe writes only `.touch`). -/
theorem restCB_snapProbeFocus (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (J : Ino) (h : NamesH) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d none (some (true, some (J, h))) ⊢
      osNames (L := atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk J h h'⌝ -∗ osNames (L := atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) h' -∗
        restCB c eqD o W Rm L γR γM d none (some (true, some (J, h'))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  obtain ⟨rfl, hom, -⟩ := hf.2.2.2.2.2.2 rfl
  rcases om with _ | ⟨jm, hm⟩
  · exact absurd rfl hom
  isimp only [orow_none, linkNew_true, orow_some] at Hos
  icases Hos with ⟨%hME, Ha, %hdb, HJ⟩
  iframe HJ
  iintro %h' %hok HJ'
  have e1 : linkAt (some (true, some (J, h))) true = true := rfl
  isimp only [orow_some, e1, probeAt_none, snapOf_none_true, snapGc_true, lvlRow_pend] at Hl1
  icases Hl1 with ⟨%hp1, Hcm, Htm, %h1, ⟨%hlp, %hlf⟩, Hc1⟩
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, some (jm, hm), none, M, E
  isplitr
  · ipureintro
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun _ h => (by cases h), fun h => (by cases h),
      fun _ => ⟨rfl, by simp, rfl⟩⟩
  iframe HpR HpM
  isplitl [Hl0]
  · iapply lvlRow_wk L jd hd go!"member" (some (jm, hm)) (probeAt none false) (probeAt none false)
      (linkAt (some (true, some (J, h))) false) (linkAt (some (true, some (J, h'))) false) rfl rfl $$ Hl0
  isplitl [Hcm Htm Hc1]
  · isimp only [orow_some]
    iapply lvlRow_wk L jm hm go!"snap" (snapOf none (some (true, some (J, h')))) false (probeAt none true) true
      (linkAt (some (true, some (J, h'))) true) rfl rfl
    rw [lvlRow_pend]
    iframe Hcm Htm
    isplitr; · ipureintro; exact ⟨hp1.1, fun h => by cases h⟩
    iexists h1
    iframe Hc1
    ipureintro
    refine ⟨⟨hlp.1, hlp.2.1, hlp.2.2⟩, fun g' x' e2 e3 K hG hK => ?_⟩
    cases e3
    exact lvlFactK_step hok (hlf g' (J, h) e2 rfl K hG hK)
  isplitl [Ha HJ']
  · isimp only [orow_none, linkNew_true, orow_some]
    iframe Ha HJ'
    ipureintro; exact ⟨hME, by rw [touchOk_cur hok _ (by decide)]; exact hdb⟩
  iapply dataRootCBw_wk c L R none _ _ _ _ rfl rfl $$ Hroot

end restS

section repS
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A step of the rest arm's window on the representation, at any outcome, the probe and link values both moving**
(I-B; `bornRep_focusO` with the link window `k' t` too). -/
theorem bornRep_focusOK {T : Type} (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW)
    (k : Option LinkW) (X A : IProp GF) (B : T → IProp GF) (p' : T → Option ProbeW) (k' : T → Option LinkW)
    (hF : ∀ n d, restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k ∗ X ⊢
      A ∗ ∀ t, B t -∗ restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d (p' t) (k' t)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p k) ∗ X ⊢
      A ∗ ∀ t, B t ==∗ dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v (p' t) (k' t)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hrep, Hv, Hx⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  icases hF n d $$ [Hc Hx] with ⟨Ha, Hk⟩
  · iframe Hc Hx
  iframe Ha
  iintro %t Hb'
  ihave Hc := Hk $$ %t Hb'
  imod ghostVar_update_halves (BornPh.rest v (p' t) (k' t)) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest v (p' t) (k' t))
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hw

/-- (Data/K1 lead 32, ledger "the snap link window" item 5) **The snap window opened on the representation**
(`restCB_snapOpen`): at the view `rest none none`, with the member directory made, either there is no snapshot
directory and code takes the window (the view at `rest none none (some (true, none))`), or there is one (an earlier
attempt's, durable) and nothing is opened. -/
theorem bornRep_snapOpen (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (R' : Roots) {Em : CoPset} (hE : ↑osShN ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ osSharedInv (L := atCtxD L) R' -∗ Robust.dataPin g.γR R' -∗ memberMadeB c L g -∗
      dataRepB c eqD L g γd γf WLb -∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ={Em}=∗
      (∃ (jm : Ino) (h1 : NamesH), ⌜RootsOk R' ∧ filepath.CleanAbs c.dd ∧ h1.cur !! go!"snap" = none ∧
          restrictN (.only [go!"snap"]) h1.cur = h1.cur⌝ ∗
        memberAtB c L g.γR jm ∗
        osPathS (L := atCtxD L) R' (child c.dd go!"member") (DFrac.own (1 : Qp).half.half) jm ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h1 ∗
        osCallPerm (L := atCtxD L) (callKey R' (child c.dd go!"member")) 1 ∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (true, none)))) ∨
      (∃ (J : Ino) (h : NamesH) (qc : Qp), osCallPerm (L := atCtxD L) (callKey R' c.dd) qc ∗ snapTouchOwn h ∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none none (some (J, h)))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hsi #HpR' #Hmm Hrep Hv
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  imod restCB_snapOpen c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g g.γM d R' hE $$ Hsi HpR' Hmm Hc
    with (⟨%jm, %h1, %hf, #HmA, Hp, Hh, Hq, Hc⟩ | ⟨%J, %h, %qc, Hq, Ht, Hc⟩)
  · imod ghostVar_update_halves (BornPh.rest none none (some (true, none))) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imodintro
    ileft
    iexists jm, h1
    iframe HmA Hp Hh Hq Hv
    isplitr; · ipureintro; exact hf
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest none none (some (true, none)))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hc Hw
  · imod ghostVar_update_halves (BornPh.rest none none none (some (J, h))) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imodintro
    iright
    iexists J, h, qc
    iframe Hq Ht Hv
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest none none none (some (J, h)))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hc Hw

/-- (I-F, I-B; Data/K1 lead 31, ledger "the snap link window" item 5) **The snap `mkdir` lender's state**: code's
quarter of the member directory's `snap` link claim (its names `snap`'s only), the member directory `jm`
(`memberAtB`), and code's half of the view at the snap window while `snap` names nothing (none after: the view's half
has moved into `mkLdJS`). -/
def mkLdS (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (jm : Ino) (h : NamesH) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h ∗
    ⌜restrictN (.only [go!"snap"]) h.cur = h.cur⌝ ∗ memberAtB c L g.γR jm ∗
    match h.cur !! go!"snap" with
    | none => ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (true, none)))
    | some _ => iprop(emp))

/-- (I-F, I-B; Data/K1 lead 31) **The new snapshot directory's lender state**: code's half of the view at the snap
window naming it, at its claim now. -/
def mkLdJS (g : DataGB) (J : Ino) (hJ : NamesH) : IProp GF :=
  ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (true, some (J, hJ))))

theorem mkLdS_none (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (jm : Ino) (h : NamesH)
    (hn : h.cur !! go!"snap" = none) :
    mkLdS c L g jm h = iprop(osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h ∗
      ⌜restrictN (.only [go!"snap"]) h.cur = h.cur⌝ ∗ memberAtB c L g.γR jm ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (true, none)))) := by
  unfold mkLdS; rw [hn]

theorem mkLdS_some (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (jm : Ino) (h : NamesH) (n : Node)
    (hn : h.cur !! go!"snap" = some n) :
    mkLdS c L g jm h = iprop(osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h ∗
      ⌜restrictN (.only [go!"snap"]) h.cur = h.cur⌝ ∗ memberAtB c L g.γR jm ∗ emp) := by
  unfold mkLdS; rw [hn]

/-- (I-F, I-B; Data/K1 lead 31) **The new snapshot directory's probe, lent by the born store**: code's half of the
view at the snap window naming `J` is the lender state of the store's half of `J`'s claim (`restCB_snapProbeFocus`). -/
theorem bornSnapProbeLend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (J : Ino) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataStoreB c img eqD L g γd γf WLb ⊢
      osNamesLend J (.except []) (1 : Qp).half (touchOk J) (mkLdJS g J) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit Hv
  iapply osAUnc_coiter _ _ _ (mkLdJS g J h) osAuMask $$ [] [Hv]
  rotate_left
  · iexact Hv
  iintro !> Hv
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold mkLdJS
  icases bornRep_focusOK (T := NamesH) c eqD L g γd γf WLb none none (some (true, some (J, h))) iprop(emp)
    (osNames (L := atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) h)
    (fun h' => iprop(⌜touchOk J h h'⌝ ∗ osNames (L := atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) h'))
    (fun _ => none) (fun h' => some (true, some (J, h')))
    (fun n d => by
      iintro ⟨Hc, -⟩
      icases restCB_snapProbeFocus c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d J h $$ Hc
        with ⟨Hh, Hk⟩
      iframe Hh
      iintro %h' ⟨%hok, Hh'⟩
      iapply Hk $$ %h' %hok Hh') $$ [Hrep Hv] with ⟨Hh, Hk⟩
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
    imod Hk $$ %h [Hh] with ⟨Hrep, Hv⟩
    · iframe Hh; ipureintro; exact hid
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iexact Hv
  · iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod Hclose with -
    imod Hk $$ %(hn o) [Hn] with ⟨Hrep, Hv⟩
    · iframe Hn; ipureintro; exact hok
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    try dsimp only
    iframe Hv Hβ'

/-- (I-F, I-B; Data/K1 lead 31, ledger "the snap link window" item 5) **The born store lends the `mkdir` of `snap`**
(`osNamesLendMk` at `¾`: the store's half of the member directory's link claim and the lender state's quarter;
`bootstrapSnapshot`'s `.lent` mode calls at `¼`): the step opens the store's invariant (`osAuMask`), agrees the store's
half with the state's quarter (`restCB_mkFocusS`, the member directory by `memberAtB`), and at the outcome takes back
`mkBkS`'s, the view's half moving to the new directory's (`mkLdJS`) when `snap` is made; the new directory's probe is
`bornSnapProbeLend`'s. -/
theorem bornMkLendS (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (jm : Ino) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataStoreB c img eqD L g γd γf WLb ⊢
      osNamesLendMk jm (.only [go!"snap"]) ((1 : Qp).half + (1 : Qp).half.half) go!"snap" (mkLdS c L g jm)
        (mkLdJS g) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -⟩
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hn HLd
    rw [mkLdS_none c L g jm h hn]
    icases HLd with ⟨Hq, %hrs, #Hma, Hv⟩
    iapply osAUnc_coiter _ _ _ iprop(osNames (L := atCtxD L) jm (.only [go!"snap"])
        (DFrac.own (1 : Qp).half.half) h ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (true, none))))
      osAuMask $$ [] [Hq Hv]
    rotate_left
    · iframe Hq Hv
    iintro !> ⟨Hq, Hv⟩
    unfold osAUncPre
    iintro Hnc
    imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
    imod Hi with (Hrep | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    icases bornRep_focusOK (T := MkO) c eqD L g γd γf WLb none none (some (true, none))
      iprop(memberAtB c L g.γR jm ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h)
      iprop(osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half.half) h)
      (mkBkS L jm h) (fun _ => none) (fun t => some (true, mkS t))
      (fun n d => restCB_mkFocusS c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d jm h hn)
      $$ [Hrep Hv Hq] with ⟨⟨Hh, Hq⟩, Hk⟩
    · iframe Hrep Hv Hq Hma
    ihave Hα := (osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half.half h).2
      $$ [Hh Hq]
    · iframe Hh Hq
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hclose
    isplitl [Hα]
    · iexact Hα
    isplitl [Hnc]
    · iexact Hnc
    isplit
    · -- abort: the window as it was
      iintro Hα
      icases (osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half.half h).1
        $$ Hα with ⟨Hh, Hq⟩
      imod Hclose with -
      imod Hk $$ %none [Hh] with ⟨Hrep, Hv⟩
      · simp only [mkBkS]; iexact Hh
      imod Hcl $$ [Hrep] with -
      · inext; ileft; iexact Hrep
      imodintro
      isplitl [Hq]
      · iexact Hq
      iexact Hv
    · iintro %o ⟨Ho, Hn⟩
      imod Hclose with -
      rcases o with _ | ⟨x, s, J⟩
      · -- nothing made
        simp only [mkOutN, mkNew, mkNames, mkHalf]
        icases (osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half.half h).1
          $$ Ho with ⟨Hh, Hq⟩
        imod Hk $$ %none [Hh] with ⟨Hrep, Hv⟩
        · simp only [mkBkS]; iexact Hh
        imod Hcl $$ [Hrep] with -
        · inext; ileft; iexact Hrep
        imodintro
        rw [mkLdS_none c L g jm h hn]
        iframe Hq Hv Hma
        ipureintro; exact hrs
      · -- `snap` made at `J`
        simp only [mkOutN, mkNew, mkHalf]
        have hmem : (NameSet.only [go!"snap"]).Mem go!"snap" := by simp [NameSet.Mem]
        have hcr : restrictN (.only [go!"snap"]) (<[go!"snap" := Node.dir J]> h.cur) =
            <[go!"snap" := Node.dir J]> h.cur := restrictN_insert_self _ hrs hmem
        rw [hcr]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJf⟩
        obtain ⟨hJcur, hJnext, hJv⟩ := hJf
        icases (osNames_halvesB L J (.except []) hJ).1 $$ HJ with ⟨HJ1, HJ2⟩
        icases (osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half.half _).1
          $$ Ho with ⟨Hh, Hq⟩
        imod Hk $$ %(some (x, s, J, hJ)) [Hh HJ1] with ⟨Hrep, Hv⟩
        · simp only [mkBkS, mkNames]
          iframe Hh HJ1
          ipureintro; exact ⟨hJcur, hJv⟩
        imod Hcl $$ [Hrep] with -
        · inext; ileft; iexact Hrep
        imodintro
        have hmc : (mkNames jm go!"snap" h (some (x, s, J))).cur !! go!"snap" = some (.dir J) := by
          simp only [mkNames, NamesH.log]; exact GMap.lookup_insert _ _ _
        rw [mkLdS_some c L g jm _ _ hmc]
        simp only [mkNames]
        iframe Hq Hma
        isplitr
        · ipureintro; first | exact ⟨hcr, trivial⟩ | exact hcr
        iexists hJ
        iframe HJ2
        isplitl [Hv]
        · unfold mkLdJS; iexact Hv
        ipureintro; exact ⟨hJcur, hJnext⟩
  · iintro !> %J
    iapply bornSnapProbeLend c img eqD L g γd γf WLb J $$ Hs

end repS

end Skel
end etcd_dist
end EtcdGrove
end Perennial
