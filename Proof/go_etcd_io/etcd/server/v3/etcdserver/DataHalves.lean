/- Lean-first (no Rocq counterpart).

# The data directory's claims split and merged (hNS H7, N2 B2; `notes/n3/h7-composition-plan.md` §3 item 10)

The ghost steps `bootstrap` takes around its spines below the data directory (`notes/n3/h7-specs.md`, N2 rev. 8):
the slot's half of a directory's claims (a `DirCl`, in `dataKeepF`'s row) and code's half joined, split at one
name or merged back at the whole claim (`osNames_splitAt`, `osNames_mergeAt`), and halved again, with the row's
crash shape (`dataLeftH`) carried across (lemmas (a)-(c): `NamesH.valAfter_restrict`, `NamesH.restrict_ents_idx`,
and the restricted histories covering the whole's entries). And `dataHalfK_intro`, which puts code's halves back
as T3's `dataHalfK` (`InvBoot.lean`, unchanged). Definitions (`DirCl.Same`) and lemmas only: `dataKeepF`,
`DirCl` and `dataHalfK` are as they were.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The pure part: two `DirCl`s of the same directory alike for the crash law -/

/-- (hNS H7, N2 B2) **`c'` is `c` for the crash law at the bound `n`**: every name has the same entry after
any crash (`DirCl.val`), and a crash set `K` keeping `c'`'s entries below `n` keeps `c`'s. -/
def DirCl.Same (j : Ino) (n : Nat) (c c' : DirCl) : Prop :=
  (∀ K b, c'.val j K b = c.val j K b) ∧
  ∀ K : Nat → Prop, (∀ h ∈ c'.hs, ∀ y e E, (y, e, E) ∈ h.ents → y < n → K y) →
    ∀ h ∈ c.hs, ∀ y e E, (y, e, E) ∈ h.ents → y < n → K y

/-- (hNS H7, N2 B2, lemma (c)) **A whole claim's history split at `x`** is the same for the crash law: each entry
writes one of the directory's names (`osNames_entsWrite`), so it is (by index) in one of the two restrictions. -/
theorem DirCl.same_split (j : Ino) (x : GoString) (n : Nat) (h : NamesH)
    (hw : ∀ xe ∈ h.ents, ∃ b, (NameSet.except []).Mem b ∧ xe.2.1.op.Writes j b) :
    DirCl.Same j n (.whole h) (.split x (h.restrict j (.only [x])) (h.restrict j (.except [x]))) := by
  classical
  constructor
  · intro K b
    simp only [DirCl.val]
    split
    · rename_i hb
      exact NamesH.valAfter_restrict h j _ K b (by subst hb; simp [NameSet.Mem])
    · rename_i hb
      exact NamesH.valAfter_restrict h j _ K b (by simp [NameSet.Mem, hb])
  · intro K hK h0 hh0 y e E hm hy
    simp only [DirCl.hs, List.mem_singleton] at hh0
    subst hh0
    obtain ⟨b, -, hwb⟩ := hw (y, e, E) hm
    by_cases hb : b = x
    · refine hK (h0.restrict j (.only [x])) (by simp [DirCl.hs]) y e (restrictN (.only [x]) E) ?_ hy
      unfold NamesH.restrict
      exact List.mem_map.2 ⟨(y, e, E), List.mem_filter.2
        ⟨hm, decide_eq_true ⟨b, by subst hb; simp [NameSet.Mem], hwb⟩⟩, rfl⟩
    · refine hK (h0.restrict j (.except [x])) (by simp [DirCl.hs]) y e (restrictN (.except [x]) E) ?_ hy
      unfold NamesH.restrict
      exact List.mem_map.2 ⟨(y, e, E), List.mem_filter.2
        ⟨hm, decide_eq_true ⟨b, by simp [NameSet.Mem, hb], hwb⟩⟩, rfl⟩

/-- (hNS H7, N2 B2, lemmas (a), (b)) **Two claims merged at `x`** are the same for the crash law: the merged
history's restrictions are the two (`osNames_mergeAt`), whose entries are (by index) the merged one's. -/
theorem DirCl.same_merge (j : Ino) (x : GoString) (n : Nat) (h h1 h2 : NamesH)
    (e1 : h.restrict j (.only [x]) = h1) (e2 : h.restrict j (.except [x]) = h2) :
    DirCl.Same j n (.split x h1 h2) (.whole h) := by
  classical
  subst e1 e2
  constructor
  · intro K b
    simp only [DirCl.val]
    split
    · rename_i hb
      exact (NamesH.valAfter_restrict h j _ K b (by subst hb; simp [NameSet.Mem])).symm
    · rename_i hb
      exact (NamesH.valAfter_restrict h j _ K b (by simp [NameSet.Mem, hb])).symm
  · intro K hK h0 hh0 y e E hm hy
    obtain ⟨E', hE'⟩ : ∃ E', (y, e, E') ∈ h.ents := by
      simp [DirCl.hs] at hh0
      rcases hh0 with rfl | rfl
      · exact NamesH.restrict_ents_idx (xe := (y, e, E)) hm
      · exact NamesH.restrict_ents_idx (xe := (y, e, E)) hm
    exact hK h (by simp [DirCl.hs]) y e E' hE' hy

private theorem dataHs_cd (cd cd' : DirCl) (ms : DataSub) (c : NamesH) :
    c ∈ dataHs cd ms → c ∈ cd.hs ∨ c ∈ dataHs cd' ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataHs, List.mem_append] <;> grind

private theorem dataHs_cd' (cd' : DirCl) (ms : DataSub) (c : NamesH) :
    c ∈ cd'.hs → c ∈ dataHs cd' ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataHs, List.mem_append] <;> grind

private theorem dataHs_cm (cd cm cm' : DirCl) (jm : Ino) (ss : Option (Ino × NamesH)) (c : NamesH) :
    c ∈ dataHs cd (some (jm, cm, ss)) → c ∈ cm.hs ∨ c ∈ dataHs cd (some (jm, cm', ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataHs, List.mem_append] <;> grind

private theorem dataHs_cm' (cd cm' : DirCl) (jm : Ino) (ss : Option (Ino × NamesH)) (c : NamesH) :
    c ∈ cm'.hs → c ∈ dataHs cd (some (jm, cm', ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataHs, List.mem_append] <;> grind

/-- (hNS H7, N2 B2) **The row's crash shape, for the data directory's claims changed to the same**. -/
theorem dataLeftH_cd {jd : Ino} {n : Nat} {cd cd' : DirCl} {ms : DataSub} {blank : Bool}
    (hS : DirCl.Same jd n cd cd') (H : dataLeftH jd cd ms n blank) : dataLeftH jd cd' ms n blank := by
  intro K hK
  have hv : cd'.val jd K = cd.val jd K := funext (hS.1 K)
  have hcd := hS.2 K (fun c hc => hK c (dataHs_cd' cd' ms c hc))
  have H0 := H K (fun c hc => by
    rcases dataHs_cd cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h)
  unfold dataLeftP at H0 ⊢
  rw [hv]
  exact H0

/-- (hNS H7, N2 B2) **The row's crash shape, for the member directory's claims changed to the same**. -/
theorem dataLeftH_cm {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {blank : Bool}
    (hS : DirCl.Same jm n cm cm') (H : dataLeftH jd cd (some (jm, cm, ss)) n blank) :
    dataLeftH jd cd (some (jm, cm', ss)) n blank := by
  intro K hK
  have hv : cm'.val jm K = cm.val jm K := funext (hS.1 K)
  have hcm := hS.2 K (fun c hc => hK c (dataHs_cm' cd cm' jm ss c hc))
  have H0 := H K (fun c hc => by
    rcases dataHs_cm cd cm cm' jm ss c hc with h | h
    · exact hcm c h
    · exact hK c h)
  unfold dataLeftP at H0 ⊢
  obtain ⟨h1, h2, h3⟩ := H0
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm0, cm0, ss0, hms, hm, h4, h5, h6⟩
  · exact Or.inl h3
  · right
    simp only [Option.some.injEq, Prod.mk.injEq] at hms
    obtain ⟨rfl, rfl, rfl⟩ := hms
    refine ⟨jm, cm', ss, rfl, hm, ?_, ?_, ?_⟩ <;> rw [hv] <;> assumption

/-! ## The claims: the slot's half and code's, split and merged -/

section halves
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {E : CoPset}

private theorem dhHalves (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (GF := GF) j N (DFrac.own 1) h ⊣⊢
      osNames j N (DFrac.own (1 : Qp).half) h ∗ osNames j N (DFrac.own (1 : Qp).half) h := by
  have h2 := osNames_frac (GF := GF) j N (1 : Qp).half (1 : Qp).half h
  rw [Qp.half_add_half] at h2
  exact h2

/-- (hNS H7, N2 B2) A split directory's claims are its two claims. -/
theorem DirCl.own_split (j : Ino) (q : Qp) (x : GoString) (h1 h2 : NamesH) :
    DirCl.own (GF := GF) j q (.split x h1 h2) ⊣⊢
      osNames j (.only [x]) (DFrac.own q) h1 ∗ osNames j (.except [x]) (DFrac.own q) h2 := by
  unfold DirCl.own DirCl.claims
  constructor
  · iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H2⟩
    ihave H2 := BigSepL.bigSepL_singleton.1 $$ H2
    isplitl [H1]
    · iexact H1
    · iexact H2
  · iintro ⟨H1, H2⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H1]
    · iexact H1
    · iapply BigSepL.bigSepL_singleton.2
      iexact H2

/-- (hNS H7, N2 B2) **A directory's claims split at `x`**: the slot's half of the whole claim (in a `DirCl`) and
code's half joined (they agree), split at `x` (`osNames_splitAt`) and halved again; the two `DirCl`s the same for
the crash law. -/
theorem DirCl.split_half (R : Roots) (j : Ino) (x : GoString) (h hc : NamesH) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ DirCl.own (GF := GF) j (1 : Qp).half (.whole h) -∗
      osNames j (.except []) (DFrac.own (1 : Qp).half) hc ={E}=∗
      DirCl.own j (1 : Qp).half (.split x (h.restrict j (.only [x])) (h.restrict j (.except [x]))) ∗
      osNames j (.only [x]) (DFrac.own (1 : Qp).half) (h.restrict j (.only [x])) ∗
      osNames j (.except [x]) (DFrac.own (1 : Qp).half) (h.restrict j (.except [x])) ∗
      ⌜hc = h ∧ ∀ n, DirCl.Same j n (.whole h)
        (.split x (h.restrict j (.only [x])) (h.restrict j (.except [x])))⌝ := by
  iintro #Hsi Hw Hc
  ihave Hw := (DirCl.own_whole (GF := GF) j (1 : Qp).half h).1 $$ Hw
  icases osNames_agree j (.except []) _ _ h hc $$ Hw Hc with %he
  subst he
  ihave H := (dhHalves (GF := GF) j (.except []) h).2 $$ [Hw Hc]
  · isplitl [Hw]
    · iexact Hw
    · iexact Hc
  imod osNames_entsWrite R j _ _ h hE $$ Hsi H with ⟨H, %hw⟩
  imod osNames_splitAt R j x h hE $$ Hsi H with ⟨H1, H2⟩
  icases (dhHalves (GF := GF) j _ _).1 $$ H1 with ⟨H1a, H1b⟩
  icases (dhHalves (GF := GF) j _ _).1 $$ H2 with ⟨H2a, H2b⟩
  imodintro
  isplitl [H1a H2a]
  · iapply (DirCl.own_split (GF := GF) j (1 : Qp).half x _ _).2
    isplitl [H1a]
    · iexact H1a
    · iexact H2a
  isplitl [H1b]
  · iexact H1b
  isplitl [H2b]
  · iexact H2b
  ipureintro
  exact ⟨rfl, fun n => DirCl.same_split j x n h hw⟩

/-- (hNS H7, N2 B2) **A directory's claims merged back at `x`**: the slot's halves of the two claims and code's
joined (they agree), merged (`osNames_mergeAt`) and halved again; the two `DirCl`s the same for the crash law,
and the merged claim's names now those of the two. -/
theorem DirCl.merge_half (R : Roots) (j : Ino) (x : GoString) (h1 h2 h1c h2c : NamesH) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ DirCl.own (GF := GF) j (1 : Qp).half (.split x h1 h2) -∗
      osNames j (.only [x]) (DFrac.own (1 : Qp).half) h1c -∗
      osNames j (.except [x]) (DFrac.own (1 : Qp).half) h2c ={E}=∗
      ∃ h, DirCl.own j (1 : Qp).half (.whole h) ∗ osNames j (.except []) (DFrac.own (1 : Qp).half) h ∗
        ⌜h1c = h1 ∧ h2c = h2 ∧ (∀ n, DirCl.Same j n (.split x h1 h2) (.whole h)) ∧
          ∀ b, h.cur !! b = if b = x then h1.cur !! b else h2.cur !! b⌝ := by
  iintro #Hsi Hs H1c H2c
  icases (DirCl.own_split (GF := GF) j (1 : Qp).half x h1 h2).1 $$ Hs with ⟨H1, H2⟩
  icases osNames_agree j (.only [x]) _ _ h1 h1c $$ H1 H1c with %he1
  icases osNames_agree j (.except [x]) _ _ h2 h2c $$ H2 H2c with %he2
  subst he1 he2
  ihave H1 := (dhHalves (GF := GF) j (.only [x]) h1).2 $$ [H1 H1c]
  · isplitl [H1]
    · iexact H1
    · iexact H1c
  ihave H2 := (dhHalves (GF := GF) j (.except [x]) h2).2 $$ [H2 H2c]
  · isplitl [H2]
    · iexact H2
    · iexact H2c
  imod osNames_mergeAt R j x h1 h2 hE $$ Hsi H1 H2 with ⟨%h, H, %hm⟩
  obtain ⟨e1, e2, -⟩ := hm
  icases (dhHalves (GF := GF) j _ _).1 $$ H with ⟨Ha, Hb⟩
  imodintro
  iexists h
  isplitl [Ha]
  · iapply (DirCl.own_whole (GF := GF) j (1 : Qp).half h).2
    iexact Ha
  isplitl [Hb]
  · iexact Hb
  ipureintro
  refine ⟨rfl, rfl, fun n => DirCl.same_merge j x n h h1 h2 e1 e2, fun b => ?_⟩
  subst e1 e2
  split
  · rename_i hb
    exact (restrictN_lookup _ h.cur b (by subst hb; simp [NameSet.Mem])).symm
  · rename_i hb
    exact (restrictN_lookup _ h.cur b (by simp [NameSet.Mem, hb])).symm

/-- (hNS H7, N2 B2) **The data directory's claims split at `x`**, in the opened row (`dataKeepF`'s `cd`, whole)
and code's half (`dataHalfK`'s): the row's crash shape carried to the split claims. -/
theorem dataHalves_split_d (R : Roots) (jd : Ino) (x : GoString) (h hc : NamesH) (ms : DataSub) (n : Nat)
    (blank : Bool) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ DirCl.own (GF := GF) jd (1 : Qp).half (.whole h) -∗
      osNames jd (.except []) (DFrac.own (1 : Qp).half) hc -∗ ⌜dataLeftH jd (.whole h) ms n blank⌝ ={E}=∗
      DirCl.own jd (1 : Qp).half (.split x (h.restrict jd (.only [x])) (h.restrict jd (.except [x]))) ∗
      osNames jd (.only [x]) (DFrac.own (1 : Qp).half) (h.restrict jd (.only [x])) ∗
      osNames jd (.except [x]) (DFrac.own (1 : Qp).half) (h.restrict jd (.except [x])) ∗
      ⌜hc = h ∧ dataLeftH jd (.split x (h.restrict jd (.only [x])) (h.restrict jd (.except [x]))) ms n blank⌝ := by
  iintro #Hsi Hw Hc %hL
  imod DirCl.split_half R jd x h hc hE $$ Hsi Hw Hc with ⟨Hs, H1, H2, %hp⟩
  imodintro
  iframe Hs H1 H2
  ipureintro
  exact ⟨hp.1, dataLeftH_cd (hp.2 n) hL⟩

/-- (hNS H7, N2 B2) **The data directory's claims merged back at `x`**, in the opened row and code's halves: the
row's crash shape carried to the whole claim, whose names now are those of the two. -/
theorem dataHalves_merge_d (R : Roots) (jd : Ino) (x : GoString) (h1 h2 h1c h2c : NamesH) (ms : DataSub)
    (n : Nat) (blank : Bool) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ DirCl.own (GF := GF) jd (1 : Qp).half (.split x h1 h2) -∗
      osNames jd (.only [x]) (DFrac.own (1 : Qp).half) h1c -∗
      osNames jd (.except [x]) (DFrac.own (1 : Qp).half) h2c -∗ ⌜dataLeftH jd (.split x h1 h2) ms n blank⌝ ={E}=∗
      ∃ h, DirCl.own jd (1 : Qp).half (.whole h) ∗ osNames jd (.except []) (DFrac.own (1 : Qp).half) h ∗
        ⌜h1c = h1 ∧ h2c = h2 ∧ dataLeftH jd (.whole h) ms n blank ∧
          ∀ b, h.cur !! b = if b = x then h1.cur !! b else h2.cur !! b⌝ := by
  iintro #Hsi Hs H1c H2c %hL
  imod DirCl.merge_half R jd x h1 h2 h1c h2c hE $$ Hsi Hs H1c H2c with ⟨%h, Hw, Hc, %hp⟩
  imodintro
  iexists h
  iframe Hw Hc
  ipureintro
  exact ⟨hp.1, hp.2.1, dataLeftH_cd (hp.2.2.1 n) hL, hp.2.2.2⟩

/-- The member directory's claims in the sub-row, taken out and put back as any `DirCl`. -/
private theorem dataSubRow_cm (e : Bool) (q : Qp) (jm : Ino) (cm : DirCl) (ss : Option (Ino × NamesH)) :
    dataSubRow (GF := GF) e q (some (jm, cm, ss)) -∗
      cm.own jm q ∗ ∀ cm' : DirCl, cm'.own jm q -∗ dataSubRow e q (some (jm, cm', ss)) := by
  rcases e with _ | _ <;> rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataSubRow, dataSubClaims]
  · iintro H
    isplitl [H]
    · iexact H
    · iintro %cm' H'
      iexact H'
  · iintro ⟨H, Hs⟩
    isplitl [H]
    · iexact H
    · iintro %cm' H'
      isplitl [H']
      · iexact H'
      · iexact Hs
  · iintro H
    isplitl [H]
    · iexact H
    · iintro %cm' H'
      iexact H'
  · iintro ⟨H, Hs⟩
    isplitl [H]
    · iexact H
    · iintro %cm' H'
      isplitl [H']
      · iexact H'
      · iexact Hs

/-- (hNS H7, N2 B2) **The member directory's claims split at `x`**, in the opened row (`dataSubRow`'s `cm`,
whole) and code's half (`dataHalfK`'s): the row's crash shape carried to the split claims. -/
theorem dataHalves_split_m (R : Roots) (jd jm : Ino) (cd : DirCl) (x : GoString) (h hc : NamesH)
    (ss : Option (Ino × NamesH)) (e : Bool) (n : Nat) (blank : Bool) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ dataSubRow (GF := GF) e (1 : Qp).half (some (jm, .whole h, ss)) -∗
      osNames jm (.except []) (DFrac.own (1 : Qp).half) hc -∗
      ⌜dataLeftH jd cd (some (jm, .whole h, ss)) n blank⌝ ={E}=∗
      dataSubRow e (1 : Qp).half (some (jm, .split x (h.restrict jm (.only [x])) (h.restrict jm (.except [x])), ss)) ∗
      osNames jm (.only [x]) (DFrac.own (1 : Qp).half) (h.restrict jm (.only [x])) ∗
      osNames jm (.except [x]) (DFrac.own (1 : Qp).half) (h.restrict jm (.except [x])) ∗
      ⌜hc = h ∧ dataLeftH jd cd
        (some (jm, .split x (h.restrict jm (.only [x])) (h.restrict jm (.except [x])), ss)) n blank⌝ := by
  iintro #Hsi Hr Hc %hL
  icases dataSubRow_cm e _ jm _ ss $$ Hr with ⟨Hw, Hback⟩
  imod DirCl.split_half R jm x h hc hE $$ Hsi Hw Hc with ⟨Hs, H1, H2, %hp⟩
  imodintro
  iframe H1 H2
  isplitl [Hs Hback]
  · iapply Hback
    iexact Hs
  ipureintro
  exact ⟨hp.1, dataLeftH_cm (hp.2 n) hL⟩

/-- (hNS H7, N2 B2) **The member directory's claims merged back at `x`**, in the opened row and code's halves:
the row's crash shape carried to the whole claim, whose names now are those of the two. -/
theorem dataHalves_merge_m (R : Roots) (jd jm : Ino) (cd : DirCl) (x : GoString) (h1 h2 h1c h2c : NamesH)
    (ss : Option (Ino × NamesH)) (e : Bool) (n : Nat) (blank : Bool) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ dataSubRow (GF := GF) e (1 : Qp).half (some (jm, .split x h1 h2, ss)) -∗
      osNames jm (.only [x]) (DFrac.own (1 : Qp).half) h1c -∗
      osNames jm (.except [x]) (DFrac.own (1 : Qp).half) h2c -∗
      ⌜dataLeftH jd cd (some (jm, .split x h1 h2, ss)) n blank⌝ ={E}=∗
      ∃ h, dataSubRow e (1 : Qp).half (some (jm, .whole h, ss)) ∗
        osNames jm (.except []) (DFrac.own (1 : Qp).half) h ∗
        ⌜h1c = h1 ∧ h2c = h2 ∧ dataLeftH jd cd (some (jm, .whole h, ss)) n blank ∧
          ∀ b, h.cur !! b = if b = x then h1.cur !! b else h2.cur !! b⌝ := by
  iintro #Hsi Hr H1c H2c %hL
  icases dataSubRow_cm e _ jm _ ss $$ Hr with ⟨Hs, Hback⟩
  imod DirCl.merge_half R jm x h1 h2 h1c h2c hE $$ Hsi Hs H1c H2c with ⟨%h, Hw, Hc, %hp⟩
  imodintro
  iexists h
  iframe Hc
  isplitl [Hw Hback]
  · iapply Hback
    iexact Hw
  ipureintro
  exact ⟨hp.1, hp.2.1, dataLeftH_cm (hp.2.2.1 n) hL, hp.2.2.2⟩

end halves

/-! ## Code's halves put back as T3's `dataHalfK` -/

section intro
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- (hNS H7, N2 B2) **Code's halves of the data directory's claims, with its spine and the file extension's
invariants, are T3's `dataHalfK`** (`InvBoot.lean`, as defined), at the program's file extension instances. -/
theorem dataHalfK_intro [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll]
    (dd : GoString) (R : Fs.Roots) (dq : DFrac) (qc : Qp) (jd jm js : Fs.Ino) (hd hm hs : Fs.NamesH)
    (hf : dd.length < 2 ^ 60 ∧
      hd.cur !! go!"member" = some (.dir jm) ∧ hd.cur !! go!".touch" = none ∧
      (∀ b, (hd.cur !! b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      hm.cur !! go!"snap" = some (.dir js) ∧ hm.cur !! go!".touch" = none ∧
      (∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧
      hs.cur !! go!".touch" = none ∧ (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"])) :
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R dd dq jd ∗
      Fs.osCallPerm (Fs.callKey R dd) qc ∗
      Fs.osNames jd (.except []) (DFrac.own (1 : Qp).half) hd ∗
      Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) hm ∗
      Fs.osNames js (.except [go!"db"]) (DFrac.own (1 : Qp).half) hs ⊢
    dataHalfK (GF := GF) dd := by
  unfold dataHalfK
  rw [backend.onFs_eq]
  iintro ⟨Hi, Hsh, Ha, Hp, Hc, Hd, Hm, Hs⟩
  iexists R, dq, qc, jd, jm, js, hd, hm, hs
  iframe Hi Hsh Ha Hp Hc Hd Hm Hs
  ipureintro
  exact hf

end intro

end EtcdGrove
end Perennial
