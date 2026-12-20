/- Lean-first (no Rocq counterpart).

**The member directory's `mkdir` window: the per-crash facts** (Data/K1 lead 26; I-F; ledger "the mkdir window",
addendum 4). `TouchDirAll(cfg.MemberDir())` (`bootstrap.go:68`) makes the missing member directory with `os.Mkdir`
(`fileutil.go:36-45`), probes it, then syncs the parent. `os.Mkdir.specS`'s `mkNew` knows the new directory's claim only
at the crashes that keep the `mkdir` (`K x`); a crash dropping it may find an earlier life of the inode there. So a level's
crash facts are stated per crash (`lvlFactK`) and held by the link above it, guarded by the link's crash value: after
the `mkdir` the guard gives `K x` (`linkPend_mk`), and `K x` gives the new level's facts (`lvlFactK_new`); probe steps
keep them at each crash (`lvlFactK_step`).

(Data/K1 lead 28) The window's steps on the store: the `mkdir` (`restCB_mkFocus` on the rest arm, `bornMkLend` the
lender `TouchDirAll`'s `.absent` takes, at `¾`: the store's half of the link claim and the quarter in code's lender
state `mkLdB`) and the link's close (`restCB_linkClose`: the joined claim, committed, the durable link).
`dataBornTouchMember_wp` (`DataBornFDB.lean`) is the call over them.

Defs tier: lemmas; no proof of a Go function's `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTouch
public import Proof.os.NamesLend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section pure
variable [GooseExts]

/-- (I-F) **A new directory's facts at a crash keeping its `mkdir`** (`mkNew`'s): empty now and at the crash. -/
theorem lvlFactK_new {J : Ino} {hJ : NamesH} {x : Nat} (child : GoString) (hcur : hJ.cur = ∅)
    (hv : ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none) {K : Nat → Prop} (hK : K x) :
    lvlFactK J hJ child K := by
  refine ⟨fun b _ => by rw [hv K hK b, hcur]; rfl, ?_, fun b hb => by rw [hv K hK b] at hb; cases hb⟩
  unfold touchP
  exact .inl (hv K hK _)

/-- (I-F; addendum 4) **The link claim after the `mkdir` of `J` at `x`**: from a pending link naming nothing (`linkPend
… none`), the claim with the `mkdir` logged (`c` its names after, `b` the directory `J`) is a pending link naming `J`,
and every crash finding `J` there keeps `x`. -/
theorem linkPend_mk {j : Ino} {b : GoString} {h : NamesH} {o : Ino × NamesH} {x s : Nat} {c : Ents}
    {G : (Nat → Prop) → Prop}
    (hp : linkPend j b none h G) (hc : c !! b = some (.dir o.1)) (hcr : restrictN (.only [b]) c = c) :
    linkPend j b (some o) (h.log x (mkEnt j b o.1 s) c) G ∧
      ∀ K : Nat → Prop, G K → (h.log x (mkEnt j b o.1 s) c).valAfter j K b = some (.dir o.1) → K x := by
  classical
  have h0 : ∀ K : Nat → Prop, G K → h.valAfter j K b = none := fun K hG => by
    rcases hp.2.1 K hG with e | e
    · exact e
    · rw [e]; exact hp.1
  have hw : (mkEnt j b o.1 s).op.Writes j b := .inl (by simp [mkEnt, MetaOp.slots])
  have hlast : ∀ K : Nat → Prop, K x → (h.log x (mkEnt j b o.1 s) c).valAfter j K b = c !! b := by
    intro K hK
    unfold NamesH.valAfter NamesH.log
    simp [List.filter_append, hK, hw]
  have hskip : ∀ K : Nat → Prop, ¬ K x → (h.log x (mkEnt j b o.1 s) c).valAfter j K b = h.valAfter j K b := by
    intro K hK
    unfold NamesH.valAfter NamesH.log
    simp [List.filter_append, hK]
  refine ⟨⟨by simp [NamesH.log, hc], fun K hG => ?_, by simpa [NamesH.log] using hcr⟩, fun K hG hK => ?_⟩
  · by_cases hK : K x
    · exact .inr (by rw [hlast K hK]; rfl)
    · exact .inl (by rw [hskip K hK, h0 K hG])
  · refine Classical.byContradiction fun hn => ?_
    rw [hskip K hn, h0 K hG] at hK
    cases hK

end pure

section restMk
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-F; Data/K1 lead 28, ledger "the mkdir window") **A `mkdir`'s outcome, as the window sees it**: nothing made,
or `member` made at the log index `x` (begun at `s`) naming `J`, whose new claim is `hJ`. -/
abbrev MkO : Type := Option (Nat × Nat × Ino × NamesH)

/-- (I-F; Data/K1 lead 28) **The probe window after a `mkdir`'s outcome**: none, or the new member directory's probe
(the store keeps half of its new claim, code the other; the call permission lent whole). -/
@[reducible] def mkP : MkO → Option ProbeW
  | none => none
  | some (_, _, J, hJ) => some (true, hJ, 1, J, false)

/-- (I-F; Data/K1 lead 28) **What the store takes back at a `mkdir`'s outcome**: its half of the link claim (as it
was, or with the `mkdir` logged: `mkNames`), and at a new directory its half of the new claim with `mkNew`'s facts. -/
def mkBk (L : GooseLocalGS GF) (jd : Ino) (h : NamesH) : MkO → IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  fun
  | none => osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h
  | some (x, s, J, hJ) => iprop(⌜hJ.cur = ∅ ∧ ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none⌝ ∗
      osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half)
        (mkNames jd go!"member" h (some (x, s, J))) ∗
      osNames (L := Robust.atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) hJ)

/-- (I-F; Data/K1 lead 28) **A new level, probed**: an empty directory's half claim is its level row with no child, in
the probe window, below a link (no facts of its own). -/
theorem lvlRow_newB (L : GooseLocalGS GF) (J : Ino) (hJ : NamesH) (child : GoString) (hJcur : hJ.cur = ∅) :
    osNames (L := Robust.atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) hJ ⊢
      lvlRow L J hJ child none true false false := by
  rw [lvlRow_none]
  simp only [lvlDq, lvlTouch, lvlOwnP]
  iintro H
  iframe H
  isplitr
  · ipureintro; refine ⟨trivial, ?_⟩; rw [hJcur]; rfl
  isplitl [] <;> iempintro

/-- (Data/K1 lead 31) A level's probe leftover, its claim restricted to names holding the probe's. -/
theorem lvlTouch_restrictB (L : GooseLocalGS GF) (h : NamesH) (j : Ino) (N : NameSet) (hN : N.Mem go!".touch")
    (w : Bool) : lvlTouch L h w ⊢ lvlTouch L (h.restrict j N) w := by
  cases w
  · simp only [lvlTouch]
    rw [touchLeft_congr (h := h.restrict j N) (h' := h) L (restrictN_lookup _ _ _ hN)]
  · exact .rfl

/-- A level row at equal window and link bits. -/
theorem lvlRow_wk (L : GooseLocalGS GF) (j : Ino) (h : NamesH) (child : GoString) (o : Option (Ino × NamesH))
    (w w' pk pk' : Bool) (e : w = w') (e' : pk = pk') {top : Bool} {gc : Option GoString} {kq : Option Qp} :
    lvlRow L j h child o w pk top gc kq ⊢ lvlRow L j h child o w' pk' top gc kq := by
  subst e e'; exact .rfl

/-- (I-F; Data/K1 lead 28, ledger "the mkdir window", addendum 4 (a)) **The `mkdir` step on the rest arm's link
window** (`K = some (false, none)`, no probe window): against code's quarter of the link claim at `h` (naming no `member`),
the store's half is at `h` too; the store lends it, and takes back `mkBk`'s at the outcome: nothing made, the window as
it was; `member` made at `J`, the member level present at the new claim's half (no facts of its own: the link's
pending claim holds them per crash, `linkPend_mk`, `lvlFactK_new`), the new directory's probe window open. -/
theorem restCB_mkFocus (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (R' : Roots) (hR : RootsOk R') (jd : Ino) (hr : (c.dd, jd) ∈ R') (h : NamesH)
    (hn : h.cur !! go!"member" = none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d none (some (false, none)) ∗ Robust.dataPin γR R' ∗
        osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h ⊢
      (osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h ∗
        osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h) ∗
      ∀ t : MkO, mkBk L jd h t -∗ restCB c eqD o W Rm L γR γM d (mkP t) (some (false, none)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨H, #HpR', Hq⟩
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd', %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB γR R' R $$ HpR' HpR
  subst eR
  have ej := roots_root_unique R' hR c.dd jd jd' hr hf.1
  subst ej
  have e0 : linkAt (some (false, none)) false = true := rfl
  have e1 : linkAt (some (false, none)) true = false := rfl
  obtain rfl : os = none := hf.2.2.2.2.2.1 e0
  isimp only [e0, lvlRow_pend, probeAt_none] at Hl0
  icases Hl0 with ⟨%hp0, Hcd, Ht, %h1, %hl1, Hc1⟩
  ihave %e := osNames_agree (L := Robust.atCtxD L) jd (.only [go!"member"]) _ _ h1 h $$ Hc1 Hq
  have e' := e.symm
  subst e'
  obtain rfl : om = none := by
    have := hl1.1.1
    rw [hn] at this
    rcases om with _ | x
    · rfl
    · cases this
  isplitl [Hc1 Hq]; · iframe Hc1 Hq
  iintro %t Hb
  have hmem : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
  rcases t with _ | ⟨x, s, J, hJ⟩
  · -------------------------------------------------- nothing made: the window as it was
    simp only [mkBk, mkP]
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R', jd, hd, none, none, M, E
    isplitr; · ipureintro; exact hf
    iframe HpR HpM Hl1 Hos Hroot
    rw [e0, lvlRow_pend]
    iframe Hcd Ht
    isplitr; · ipureintro; exact ⟨hp0.1, fun _ => hp0.2 rfl⟩
    iexists h
    iframe Hb
    ipureintro; exact hl1
  · -------------------------------------------------- `member` made at `J`
    simp only [mkBk, mkP]
    icases Hb with ⟨%hJf, Hl, HJ⟩
    obtain ⟨hJcur, hJv⟩ := hJf
    have hc : (<[go!"member" := Node.dir J]> h.cur) !! go!"member" = some (.dir (J, hJ).1) :=
      GMap.lookup_insert _ _ _
    have hcr : restrictN (.only [go!"member"]) (<[go!"member" := Node.dir J]> h.cur) =
        <[go!"member" := Node.dir J]> h.cur := restrictN_insert_self _ hl1.1.2.2 hmem
    have hmk := linkPend_mk (o := (J, hJ)) (x := x) (s := s) hl1.1 hc hcr
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R', jd, hd, some (J, hJ), none, M, E
    isplitr
    · ipureintro
      refine ⟨hf.1, fun _ => rfl, hf.2.2.1, hf.2.2.2.1, ?_, fun _ => rfl, fun h => (by cases h)⟩
      intro y hy
      cases hy
      exact ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
    iframe HpR HpM Hos
    isplitl [Hcd Ht Hl]
    · iapply lvlRow_wk L jd hd go!"member" (some (J, hJ)) false (probeAt (some (true, hJ, 1, J, false)) false) true
        (linkAt (some (false, none)) false) rfl rfl
      rw [lvlRow_pend]
      iframe Hcd Ht
      isplitr; · ipureintro; exact ⟨hp0.1, fun h => by cases h⟩
      iexists mkNames jd go!"member" h (some (x, s, J))
      iframe Hl
      ipureintro
      refine ⟨hmk.1, fun g y e2 e3 K hG hK => ?_⟩
      cases e2; cases e3
      exact lvlFactK_new go!"snap" hJcur hJv (hmk.2 K hG hK)
    isplitl [HJ]
    · isimp only [orow_some]
      iapply lvlRow_wk L J hJ go!"snap" none true (probeAt (some (true, hJ, 1, J, false)) true) false
        (linkAt (some (false, none)) true) rfl rfl
      iapply lvlRow_newB L J hJ go!"snap" hJcur $$ HJ
    iexact Hroot

/-- (Data/K1 lead 28) The data root's rights without a snapshot directory, the member link's window closed: half the
root's path back (the call permission stays lent to the probe window). -/
theorem dataRootCBw_linkClose (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (jd : Ino) (hr : (c.dd, jd) ∈ R)
    (q : Option Qp) (pk : Bool) (hpk : pk = true) :
    dataRootCBw c L R none q pk ∗ osPathS (L := Robust.atCtxD L) R c.dd (DFrac.own (1 : Qp).half) jd ⊢
      dataRootCBw c L R none q false := by
  subst hpk
  iintro ⟨H, Hp2⟩
  iunfold dataRootCBw at H
  icases H with ⟨%jd0, Hp, Hc⟩
  icases osPathS_rootInoW L R c.dd _ jd0 jd hr $$ Hp with ⟨%ej, Hp⟩
  obtain ⟨rfl, -⟩ := ej
  iunfold dataRootCBw
  iexists jd0
  iframe Hc
  iapply (osPathS_halvesP L R c.dd jd0).2
  iframe Hp Hp2

/-- (I-F; Data/K1 lead 28, ledger "the mkdir window", addendum 4 (b)) **The member link's window closed** (after
`TouchDirAll`'s success): code's half of the link claim (its two quarters) joins the store's, naming the member
directory `J`, every entry of it committed (`osCommitLb n`, `h'.next ≤ n`); the joined claim, discarded, is the
durable link (`osSpineDur jd [member] J`, returned: `memberMadeB`'s) and the rest link's copy, whose facts of the member
level are the pending claim's (`linkFacts`); half the root's path back. The probe window `P` (lending the call
permission whole) is kept. -/
theorem restCB_linkClose (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (P : Option ProbeW) (hq : probeQ P = some 1) (hP : ∀ x, P = some x → x.1 = true) (R' : Roots) (hR : RootsOk R')
    (jd J : Ino) (hr : (c.dd, jd) ∈ R')
    (h' : NamesH) (n : Nat) (hJ : h'.cur !! go!"member" = some (.dir J)) (hn : h'.next ≤ n) {Em : CoPset}
    (hE : ↑osShN ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ osSharedInv (L := Robust.atCtxD L) R' -∗ Robust.dataPin γR R' -∗
      restCB c eqD o W Rm L γR γM d P (some (false, none)) -∗
      osPathS (L := Robust.atCtxD L) R' c.dd (DFrac.own (1 : Qp).half) jd -∗
      osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h' -∗
      osCommitLb (L := Robust.atCtxD L) n ={Em}=∗
      restCB c eqD o W Rm L γR γM d P ∗ osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) jd [go!"member"] J := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hsi #HpR' H Hp Hq #Hlb
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd', %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB γR R' R $$ HpR' HpR
  subst eR
  have ej := roots_root_unique R' hR c.dd jd jd' hr hf.1
  subst ej
  have e0 : linkAt (some (false, none)) false = true := rfl
  obtain rfl : os = none := hf.2.2.2.2.2.1 e0
  isimp only [e0, lvlRow_pend] at Hl0
  icases Hl0 with ⟨%hp0, Hcd, Ht, %h1, %hl1, Hc1⟩
  ihave %e := osNames_agree (L := Robust.atCtxD L) jd (.only [go!"member"]) _ _ h1 h' $$ Hc1 Hq
  subst e
  obtain ⟨hm, rfl⟩ : ∃ hm, om = some (J, hm) := by
    have := hl1.1.1
    rw [hJ] at this
    rcases om with _ | ⟨J', hm⟩
    · cases this
    · simp only [Option.map_some, Option.some.injEq, Node.dir.injEq] at this
      exact ⟨hm, by rw [this]⟩
  ihave Hw := (osNames_halvesB L jd (.only [go!"member"]) h1).2 $$ [Hc1 Hq]
  · iframe Hc1 Hq
  imod osNames_histCoh (L := Robust.atCtxD L) R' jd (.only [go!"member"]) _ h1 hE $$ Hsi Hw with ⟨Hw, %hc⟩
  -- (Data/K1 lead 30, ledger "the member path's fraction") half discarded (the durable link), half kept
  icases (osNames_halvesB L jd (.only [go!"member"]) h1).1 $$ Hw with ⟨Hw, Hkeep⟩
  ihave Hkeep := linkKeep_intro L jd go!"member" (kq := memberKq none none) (q := (1 : Qp).half) rfl (J, hm) h1 hJ
    $$ Hkeep
  imod crashK.osNames_persist jd (.only [go!"member"]) _ _ $$ Hw with #Hw
  have hmem : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
  have hcl : CrashLeaves h1 jd go!"member" (· = some (.dir J)) n := by
    intro K hK
    show h1.valAfter jd K go!"member" = some (.dir J)
    rw [valAfter_congr_ents h1 jd K (fun _ => True) go!"member"
      (fun xe hxe => ⟨fun _ => trivial, fun _ => hK xe hxe (Nat.lt_of_lt_of_le (hc.1 xe hxe) hn)⟩),
      hc.2 (fun _ => True) (fun _ _ => trivial) go!"member" hmem, hJ]
  ihave #Hsp : osSpineDur (hG := ⟨G, Robust.atCtxD L⟩) jd [go!"member"] J $$ []
  · rw [osSpineDur_cons]
    iexists h1, J
    iframe Hw
    isplitr; · ipureintro; exact hJ
    isplitl
    · iunfold nameCrash
      iexists n
      iframe Hlb
      ipureintro; exact hcl
    · rw [osSpineDur_nil]; ipureintro; rfl
  imodintro
  iframe Hsp
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R', jd, hd.restrict jd (.except [go!"member"]), some (J, hm), none, M, E
  isplitr
  · ipureintro
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ⟨fun x hx => ⟨fun hx1 => ?_, (hf.2.2.2.2.1 x hx).2⟩,
      ⟨fun _ => rfl, fun h => (by cases h)⟩⟩⟩
    rw [hP x hx] at hx1; cases hx1
  iframe HpR HpM Hos
  have htm : (NameSet.except [go!"member"]).Mem go!".touch" := mem_exceptOne (by decide)
  isplitl [Hcd Ht Hkeep]
  · iapply lvlRow_wk L jd (hd.restrict jd (.except [go!"member"])) go!"member" (some (J, hm)) (probeAt P false)
      (probeAt P false) false (linkAt none false) rfl rfl
    rw [lvlRow_some]
    iframe Hcd Hsp Hkeep
    isplitr; · ipureintro; exact lvlOwnP_restrict hp0.1 _
    isplitl [Ht]
    · iapply lvlTouch_restrictB L hd jd _ htm $$ Ht
    simp only [linkCopy]
    iexists h1
    iframe Hw
    ipureintro; exact linkFacts_unguard hl1.2 (lvlFactK_of hp0.1.1 hp0.1.2)
  isplitl [Hl1]
  · isimp only [orow_some] at Hl1
    isimp only [orow_some]
    iapply lvlRow_wk L J hm go!"snap" none (probeAt P true) (probeAt P true) (linkAt (some (false, none)) true)
      (linkAt none true) rfl rfl $$ Hl1
  have hw : winQ P none = some 1 := hq
  rw [hw]
  have e1 : linkAt none false = false := rfl
  rw [e1]
  rw [show (some 1 : Option Qp) = winQ P (some (false, none)) from rfl]
  iapply dataRootCBw_linkClose c L R' jd hr (winQ P (some (false, none))) (linkAt (some (false, none)) false) rfl
  iframe Hroot Hp

end restMk

section repMk
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A step of the rest arm's window on the representation, at any outcome** (I-B; `bornRep_focusG` with code's part
`X` read and the outcome of any type `T`): a step of `restCB`'s window `p → p' t` is one on the representation, the
view's half moving with it. -/
theorem bornRep_focusO {T : Type} (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW)
    (k : Option LinkW) (X A : IProp GF) (B : T → IProp GF) (p' : T → Option ProbeW)
    (hF : ∀ n d, restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k ∗ X ⊢
      A ∗ ∀ t, B t -∗ restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d (p' t) k) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p k) ∗ X ⊢
      A ∗ ∀ t, B t ==∗ dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v (p' t) k) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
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
  imod ghostVar_update_halves (BornPh.rest v (p' t) k) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest v (p' t) k)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hw

/-- (I-F, I-B; Data/K1 lead 28, ledger "the mkdir window", addendum 4 (a)) **The `mkdir` lender's state**: code's
quarter of the member link claim (its names `member`'s only), and code's half of the view at the link window while
`member` names nothing (none after: the view's half has moved into `mkLdJB`). -/
def mkLdB (L : GooseLocalGS GF) (g : DataGB) (jd : Ino) (h : NamesH) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h ∗
    ⌜restrictN (.only [go!"member"]) h.cur = h.cur⌝ ∗
    match h.cur !! go!"member" with
    | none => ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (false, none)))
    | some _ => iprop(emp))

/-- (I-F, I-B; Data/K1 lead 28) **The new directory's lender state**: code's half of the view at its probe window, the
member link pending. -/
def mkLdJB (g : DataGB) (J : Ino) (hJ : NamesH) : IProp GF :=
  ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (true, hJ, 1, J, false)) (some (false, none)))

theorem mkLdB_none (L : GooseLocalGS GF) (g : DataGB) (jd : Ino) (h : NamesH) (hn : h.cur !! go!"member" = none) :
    mkLdB L g jd h = iprop(osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h ∗
      ⌜restrictN (.only [go!"member"]) h.cur = h.cur⌝ ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (false, none)))) := by
  unfold mkLdB; rw [hn]

theorem mkLdB_some (L : GooseLocalGS GF) (g : DataGB) (jd : Ino) (h : NamesH) (n : Node)
    (hn : h.cur !! go!"member" = some n) :
    mkLdB L g jd h = iprop(osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h ∗
      ⌜restrictN (.only [go!"member"]) h.cur = h.cur⌝ ∗ emp) := by
  unfold mkLdB; rw [hn]

/-- After the `mkdir`, the lender's state is code's quarter. -/
theorem mkLdB_quarter (L : GooseLocalGS GF) (g : DataGB) (jd : Ino) (h : NamesH) (n : Node)
    (hn : h.cur !! go!"member" = some n) :
    mkLdB L g jd h ⊢ osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h := by
  rw [mkLdB_some L g jd h n hn]
  iintro ⟨H, -, -⟩
  iexact H

/-- A spine's path is a clean absolute path (`osPathS_cleanAbsT` at a generation's context). -/
theorem osPathS_cleanAbsB (L : GooseLocalGS GF) (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) :
    osPathS (L := Robust.atCtxD L) R d dq j ⊢ osPathS (L := Robust.atCtxD L) R d dq j ∗ ⌜filepath.CleanAbs d⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro; exact WalFs.cleanAbs_joinPath hR hr hcs

theorem nameOk_memberB : NameOk go!"member" := by unfold NameOk; decide

/-- The born store's invariant's namespace is not the shared file system's. -/
theorem osShN_sub_dataBNc : (↑osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h2 : (↑dataBN : CoPset) ## ↑Fs.osShN := by unfold dataBN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h2 q ⟨hn, hq⟩⟩

/-- **The rest arm's window closed on the representation, by an update** (I-B; `bornRep_closeG` with the close an
update at `E` giving code `Y`). -/
theorem bornRep_closeU (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) (v : Option (Ino × NamesH × NamesH)) (p p' : Option ProbeW)
    (k k' : Option LinkW) (X Y : IProp GF) {E : CoPset}
    (hC : ∀ n d, restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p k ∗ X ⊢ |={E}=>
      (restCB c eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L g.γR g.γM d p' k' ∗ Y)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p k) ∗ X ⊢ |={E}=>
      (dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest v p' k') ∗ Y) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, Hx⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  imod hC n d $$ [Hc Hx] with ⟨Hc, Hy⟩
  · iframe Hc Hx
  imod ghostVar_update_halves (BornPh.rest v p' k') g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv Hy
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest v p' k')
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hc Hw

/-- The lent fraction: the store's half and the lender state's quarter. -/
theorem qp_quarters : (1 : Qp).half.half + ((1 : Qp).half + (1 : Qp).half.half) = 1 := by
  rw [Qp.add_left_comm, Qp.half_add_half, Qp.half_add_half]

/-- (I-F, I-B; Data/K1 lead 28, ledger "the mkdir window", addendum 4 (a)) **The born store lends the `mkdir` of
`member`** (`osNamesLendMk` at `¾`: the store's half of the link claim and the lender state's quarter; code calls
`TouchDirAll` at `¼`): the step opens the store's invariant (`osAuMask`), agrees the store's half with the state's
quarter (`restCB_mkFocus`), and at the outcome takes back `mkBk`'s, the view's half moving to the new directory's probe
window (`mkLdJB`) when `member` is made; the new directory's probe is lent as `bornProbeLend` lends it, at the link
window (`restCB_probeFocusM` at `K = some (false, none)`). -/
theorem bornMkLend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (R' : Roots) (hR : RootsOk R') (jd : Ino) (hr : (c.dd, jd) ∈ R') :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataStoreB c img eqD L g γd γf WLb ∗ Robust.dataPin g.γR R' ⊢
      osNamesLendMk jd (.only [go!"member"]) ((1 : Qp).half + (1 : Qp).half.half) go!"member" (mkLdB L g jd)
        (mkLdJB g) := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨#Hs, #HpR'⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -⟩
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hn HLd
    rw [mkLdB_none L g jd h hn]
    icases HLd with ⟨Hq, %hrs, Hv⟩
    iapply osAUnc_coiter _ _ _ iprop(osNames (L := Robust.atCtxD L) jd (.only [go!"member"])
        (DFrac.own (1 : Qp).half.half) h ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none (some (false, none))))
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
    icases bornRep_focusO (T := MkO) c eqD L g γd γf WLb none none (some (false, none))
      iprop(Robust.dataPin g.γR R' ∗
        osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h)
      iprop(osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h ∗
        osNames (L := Robust.atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half.half) h)
      (mkBk L jd h) mkP
      (fun n d => restCB_mkFocus c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d R' hR jd hr h hn)
      $$ [Hrep Hv Hq] with ⟨⟨Hh, Hq⟩, Hk⟩
    · iframe Hrep Hv Hq HpR'
    ihave Hα := (osNames_frac (L := Robust.atCtxD L) jd (.only [go!"member"]) (1 : Qp).half (1 : Qp).half.half h).2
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
      icases (osNames_frac (L := Robust.atCtxD L) jd (.only [go!"member"]) (1 : Qp).half (1 : Qp).half.half h).1
        $$ Hα with ⟨Hh, Hq⟩
      imod Hclose with -
      imod Hk $$ %none [Hh] with ⟨Hrep, Hv⟩
      · simp only [mkBk]; iexact Hh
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
        icases (osNames_frac (L := Robust.atCtxD L) jd (.only [go!"member"]) (1 : Qp).half (1 : Qp).half.half h).1
          $$ Ho with ⟨Hh, Hq⟩
        imod Hk $$ %none [Hh] with ⟨Hrep, Hv⟩
        · simp only [mkBk]; iexact Hh
        imod Hcl $$ [Hrep] with -
        · inext; ileft; iexact Hrep
        imodintro
        rw [mkLdB_none L g jd h hn]
        iframe Hq Hv
        ipureintro; exact hrs
      · -- `member` made at `J`
        simp only [mkOutN, mkNew, mkHalf]
        have hmem : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
        have hcr : restrictN (.only [go!"member"]) (<[go!"member" := Node.dir J]> h.cur) =
            <[go!"member" := Node.dir J]> h.cur := restrictN_insert_self _ hrs hmem
        rw [hcr]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJf⟩
        obtain ⟨hJcur, hJnext, hJv⟩ := hJf
        icases (osNames_halvesB L J (.except []) hJ).1 $$ HJ with ⟨HJ1, HJ2⟩
        icases (osNames_frac (L := Robust.atCtxD L) jd (.only [go!"member"]) (1 : Qp).half (1 : Qp).half.half _).1
          $$ Ho with ⟨Hh, Hq⟩
        imod Hk $$ %(some (x, s, J, hJ)) [Hh HJ1] with ⟨Hrep, Hv⟩
        · simp only [mkBk, mkNames]
          iframe Hh HJ1
          ipureintro; exact ⟨hJcur, hJv⟩
        imod Hcl $$ [Hrep] with -
        · inext; ileft; iexact Hrep
        imodintro
        have hmc : (mkNames jd go!"member" h (some (x, s, J))).cur !! go!"member" = some (.dir J) := by
          simp only [mkNames, NamesH.log]; exact GMap.lookup_insert _ _ _
        rw [mkLdB_some L g jd _ _ hmc]
        simp only [mkNames]
        iframe Hq
        isplitr
        · ipureintro; exact ⟨hcr, trivial⟩
        iexists hJ
        iframe HJ2
        isplitl [Hv]
        · unfold mkLdJB; iexact Hv
        ipureintro; exact ⟨hJcur, hJnext⟩
  · iintro !> %J
    have e : probeN go!"snap" false = .except [] := rfl
    have hL := bornProbeLend c img eqD L g γd γf WLb true go!"snap" 1 J false (k := some (false, none))
      (fun n d h => restCB_probeFocusM c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d h 1 J false
        (some (false, none)))
    rw [e] at hL
    have eL : mkLdJB (GF := GF) g J =
        fun hJ => ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (true, hJ, 1, J, false)) (some (false, none))) := rfl
    rw [eL]
    iapply hL $$ Hs

end repMk

end Skel
end etcd_dist
end EtcdGrove
end Perennial
