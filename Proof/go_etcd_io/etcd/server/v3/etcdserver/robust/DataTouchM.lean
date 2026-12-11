/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2 scaffolding, not for landing).** snap-lend hTM (H7-data2, 2026-12-09; ledger "snap-lend
(hTM, hSS)", "`osNamesLendMk`'s mkdir step takes `⌜h.cur !! b = none⌝`", "`mkNew` … also gives the new directory's crash
value"): the data store's lend of `TouchDirAll(member)` at the first start (`bootFirstG.touchM.law`), over
`fileutil.TouchDirAll.spec`. Plan: `logs/h7/data2/htm-sketch.md` §1.

Part 1: the pure facts of the lent `mkdir` of `member` (`dataLeftHA`, `dataMsTie`, `dataGoneTie` at the new
row `(jd, split member h' h2, some (J, whole hJ, none))`), from the new directory's crash value (`mkNew`).

Part 2 (H7-data3, 2026-12-09; htm-sketch §1 items 1-5): the pure carries of the prep split (`DirCl.Same`) and of a lent
probe step (`touchOk`, over `DirCl.setTouch`); the store opened at `.first` (`dataFirstAcc`, `dataFirst_open`); the prep
(`dataPrepM`); the lent `mkdir` (`dataMkLendM`); the lent probe of a claim of `member` (`dataProbeLend`, the new
directory's and a leftover one's); and the assembly `dataTouchM_holds` over `fileutil.TouchDirAll.spec`, the leftover
probe file a premise (`dataMTouch`, H7's ruling 2026-12-09).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Spec.os.Mkdir
public import Proof.os.NamesLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataHalves
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section pure
variable [GooseExts]

/-- An entry not kept leaves `valAfter` as it was. -/
theorem valAfter_log_of_not (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hx : ¬ K x) :
    (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  simp [hx]

/-- After a kept entry writing `b`, last in a claim's history, `b` holds what that entry left. -/
theorem valAfter_log_of (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  simp [hK, hw]

/-- The claim on `member` after its `mkdir` of `J` (`mkOutN`'s at `.only [member]`). -/
abbrev mkMemberH (jd J : Ino) (s x : Nat) (h : NamesH) : NamesH :=
  h.log x (mkEnt jd go!"member" J s) (restrictN (.only [go!"member"]) (<[go!"member" := .dir J]> h.cur))

/-- `member` after its `mkdir`: the new directory if the `mkdir` is kept, as before if not. -/
theorem mkMemberH_val (jd J : Ino) (s x : Nat) (h : NamesH) (K : Nat → Prop) :
    (K x ∧ (mkMemberH jd J s x h).valAfter jd K go!"member" = some (.dir J)) ∨
    (¬ K x ∧ (mkMemberH jd J s x h).valAfter jd K go!"member" = h.valAfter jd K go!"member") := by
  by_cases hx : K x
  · refine .inl ⟨hx, ?_⟩
    dsimp only [mkMemberH]
    rw [valAfter_log_of _ _ _ _ _ _ _ hx (.inl (by simp [mkEnt, MetaOp.slots])),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
    simp
  · exact .inr ⟨hx, valAfter_log_of_not _ _ _ _ _ _ _ hx⟩

/-- **The lent `mkdir` of `member` keeps route (A)'s shape**: from the row `(jd, split member h h2, none)` to
`(jd, split member h' h2, some (J, whole hJ, none))`, the new directory's names all absent after a crash keeping the
`mkdir` (`mkNew`'s crash value). Also `blank = false` (no row: `member` absent). -/
theorem dataLeftHA_mkdirM (jd J : Ino) (h h2 hJ : NamesH) (n x s : Nat) (blank : Bool)
    (hL : dataLeftHA jd (.split go!"member" h h2) none n blank)
    (hJv : ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none) :
    dataLeftHA jd (.split go!"member" (mkMemberH jd J s x h) h2) (some (J, .whole hJ, none)) n blank := by
  have htm : go!".touch" ≠ go!"member" := by decide
  intro K hK
  have hK0 : ∀ c ∈ dataHs (.split go!"member" h h2) none, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hy hyn
    simp only [dataHs, DirCl.hs, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with hc | hc
    · rw [hc] at hy
      exact hK (mkMemberH jd J s x h) (by simp [dataHs, DirCl.hs]) y e E
        (by simp [mkMemberH, NamesH.log, hy]) hyn
    · rw [hc] at hy
      exact hK h2 (by simp [dataHs, DirCl.hs]) y e E hy hyn
  obtain ⟨h1, h2', h3⟩ := hL K hK0
  have hbl : DirCl.val jd K (.split go!"member" h h2) go!"member" = none ∧ blank = false := by
    rcases h3 with h3 | ⟨jm, cm, ss, he, -⟩
    · exact h3
    · cases he
  have hm0 : h.valAfter jd K go!"member" = none := by
    have := hbl.1; simpa [DirCl.val] using this
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    by_cases hbm : b = go!"member"
    · subst hbm; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · apply h1 b; simpa [DirCl.val, hbm] using hb
  · have : DirCl.val jd K (.split go!"member" (mkMemberH jd J s x h) h2) go!".touch" =
        DirCl.val jd K (.split go!"member" h h2) go!".touch" := by
      simp [DirCl.val, htm]
    unfold touchP at h2' ⊢
    rw [this]; exact h2'
  · rcases mkMemberH_val jd J s x h K with ⟨hx, hv⟩ | ⟨-, hv⟩
    · refine .inr ⟨J, .whole hJ, none, rfl, by simpa [DirCl.val] using hv, ?_, ?_, .inl ⟨?_, hbl.2⟩⟩
      · intro b hb
        simp [DirCl.val, hJv K hx b] at hb
      · exact Or.inl (by simp [DirCl.val, hJv K hx])
      · simp [DirCl.val, hJv K hx]
    · refine .inl ⟨?_, hbl.2⟩
      rw [show DirCl.val jd K (.split go!"member" (mkMemberH jd J s x h) h2) go!"member" =
          (mkMemberH jd J s x h).valAfter jd K go!"member" by simp [DirCl.val]]
      rw [hv, hm0]

/-- **The lent `mkdir` of `member` ties the row to the claims** (`dataMsTie`): `member` names `J` now. -/
theorem dataMsTie_mkdirM (jd J : Ino) (h h2 hJ : NamesH) (x s : Nat) :
    dataMsTie jd (.split go!"member" (mkMemberH jd J s x h) h2) (some (J, .whole hJ, none)) := by
  intro jm cm ss he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨?_, fun js hs hss => by cases hss⟩
  rcases mkMemberH_val jd J s x h (fun _ => True) with ⟨-, hv⟩ | ⟨hx, -⟩
  · simpa [DirCl.val] using hv
  · exact absurd trivial hx

/-- **The lent `mkdir` of `member` keeps the gone tie** (`dataGoneTie`): with no snapshot directory, `db` is
unreachable at every crash, before as after. -/
theorem dataGoneTie_mkdirM (jd J : Ino) (cd cd' : DirCl) (hJ : NamesH) (n : Nat) (d : DataAbs)
    (hG : dataGoneTie jd cd none n d) : dataGoneTie jd cd' (some (J, .whole hJ, none)) n d := by
  intro _ _ _
  exact hG (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) trivial

/-- (window) The claim on `snap` after its `mkdir` of `J` (`mkOutN`'s at `.only [snap]`). -/
abbrev mkSnapH (jm J : Ino) (s x : Nat) (h : NamesH) : NamesH :=
  h.log x (mkEnt jm go!"snap" J s) (restrictN (.only [go!"snap"]) (<[go!"snap" := .dir J]> h.cur))

/-- (window, the lead's (c): the `mkdir` side) **The lent `mkdir` of `member/snap` makes `dataWinK`**: before it,
every crash keeping the entries below `n` and `member` finds `snap` absent (`dataLeftHA` at no snapshot directory);
a crash dropping the `mkdir` (`¬ K x`) reads `snap` as before (`hh'`), so one finding `snap` at `J` kept `x`. -/
theorem dataWinK_mkdirS (jd jm J : Ino) (cd : DirCl) (h h' h2 hJ : NamesH) (n x : Nat) (blank : Bool)
    (hL : dataLeftHA jd cd (some (jm, .split go!"snap" h h2, none)) n blank)
    (hh' : ∀ K : Nat → Prop, ¬ K x → h'.valAfter jm K go!"snap" = h.valAfter jm K go!"snap")
    (hsub : ∀ y ∈ h.ents, y ∈ h'.ents) :
    dataWinK jd cd (some (jm, .split go!"snap" h' h2, some (J, hJ))) n x := by
  intro K hK jm' cm' js hs he hm hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  refine Classical.byContradiction fun hx => ?_
  have hK0 : ∀ c ∈ dataHs cd (some (jm, .split go!"snap" h h2, none)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hy hyn
    simp only [dataHs, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hK c (by simp only [dataHs, List.mem_append]; exact .inl (.inl hc)) y e E hy hyn
    · simp only [DirCl.hs, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with hc | hc
      · rw [hc] at hy; exact hK h' (by simp [dataHs, DirCl.hs]) y e E (hsub _ hy) hyn
      · rw [hc] at hy; exact hK h2 (by simp [dataHs, DirCl.hs]) y e E hy hyn
  obtain ⟨-, -, h3⟩ := hL K hK0
  rcases h3 with ⟨hn, -⟩ | ⟨jm2, cm2, ss, he2, -, -, -, h5⟩
  · rw [hn] at hm; cases hm
  · simp only [Option.some.injEq, Prod.mk.injEq] at he2
    obtain ⟨rfl, rfl, rfl⟩ := he2
    rcases h5 with ⟨hsn, -⟩ | ⟨js2, hs2, hss, -⟩
    · simp only [DirCl.val, ↓reduceIte] at hs' hsn
      rw [hh' K hx, hsn] at hs'
      cases hs'
    · cases hss

/-- (window) `mkSnapH` satisfies `dataWinK_mkdirS`'s history premises. -/
theorem mkSnapH_prem (jm J : Ino) (s x : Nat) (h : NamesH) :
    (∀ K : Nat → Prop, ¬ K x → (mkSnapH jm J s x h).valAfter jm K go!"snap" = h.valAfter jm K go!"snap") ∧
    ∀ y ∈ h.ents, y ∈ (mkSnapH jm J s x h).ents :=
  ⟨fun K hx => valAfter_log_of_not _ _ _ _ _ _ _ hx, fun y hy => by simp [mkSnapH, NamesH.log, hy]⟩

end pure

/-! ## Part 2: the pure carries -/

section pure2
variable [GooseExts]

theorem _root_.Perennial.EtcdGrove.DirCl.same_refl (j : Ino) (n : Nat) (c : DirCl) : DirCl.Same j n c c :=
  ⟨fun _ _ => rfl, fun _ hK => hK⟩

theorem _root_.Perennial.EtcdGrove.DirCl.same_trans {j : Ino} {n : Nat} {a b c : DirCl} (h1 : DirCl.Same j n a b)
    (h2 : DirCl.Same j n b c) : DirCl.Same j n a c :=
  ⟨fun K x => (h2.1 K x).trans (h1.1 K x), fun K hK => h1.2 K (h2.2 K hK)⟩

theorem dataHs_mem_cdT (cd cd' : DirCl) (ms : DataSub) (c : NamesH) :
    c ∈ dataHs cd ms → c ∈ cd.hs ∨ c ∈ dataHs cd' ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataHs, List.mem_append] <;> grind

theorem dataHs_cd_memT (cd' : DirCl) (ms : DataSub) (c : NamesH) :
    c ∈ cd'.hs → c ∈ dataHs cd' ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataHs, List.mem_append] <;> grind

theorem dataHs_mem_cmT (cd cm cm' : DirCl) (jm : Ino) (ss : Option (Ino × NamesH)) (c : NamesH) :
    c ∈ dataHs cd (some (jm, cm, ss)) → c ∈ cm.hs ∨ c ∈ dataHs cd (some (jm, cm', ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataHs, List.mem_append] <;> grind

theorem dataHs_cm_memT (cd cm' : DirCl) (jm : Ino) (ss : Option (Ino × NamesH)) (c : NamesH) :
    c ∈ cm'.hs → c ∈ dataHs cd (some (jm, cm', ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> simp only [dataHs, List.mem_append] <;> grind

/-- `dataLeftHA` for the data directory's claims changed to the same (`DirCl.Same`). -/
theorem dataLeftHA_cd {jd : Ino} {n : Nat} {cd cd' : DirCl} {ms : DataSub} {blank : Bool}
    (hS : DirCl.Same jd n cd cd') (H : dataLeftHA jd cd ms n blank) : dataLeftHA jd cd' ms n blank := by
  intro K hK
  have hv : cd'.val jd K = cd.val jd K := funext (hS.1 K)
  have hcd := hS.2 K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  have H0 := H K (fun c hc => by
    rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h)
  unfold dataLeftPA at H0 ⊢
  rw [hv]
  exact H0

/-- `dataGoneTie` for the data directory's claims changed to the same. -/
theorem dataGoneTie_cd {jd : Ino} {n : Nat} {cd cd' : DirCl} {ms : DataSub} {d : DataAbs}
    (hS : DirCl.Same jd n cd cd') (H : dataGoneTie jd cd ms n d) : dataGoneTie jd cd' ms n d := by
  intro K hK hg
  have hcd := hS.2 K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  refine H K (fun c hc => ?_) ?_
  · rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h
  · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · exact True.intro
    · exact True.intro
    · simp only [dataDbGoneK] at hg ⊢
      rw [← hS.1 K go!"member"]
      exact hg

/-- `dataMsTie` for the data directory's claims changed to the same. -/
theorem dataMsTie_cd {jd : Ino} {n : Nat} {cd cd' : DirCl} {ms : DataSub}
    (hS : DirCl.Same jd n cd cd') (H : dataMsTie jd cd ms) : dataMsTie jd cd' ms := by
  intro jm cm ss he
  obtain ⟨h1, h2⟩ := H jm cm ss he
  exact ⟨(hS.1 _ _).trans h1, h2⟩

/-- (window) `dataWinH` for the data directory's claims changed to the same. -/
theorem dataWinH_cd {jd : Ino} {n : Nat} {cd cd' : DirCl} {ms : DataSub}
    (hS : DirCl.Same jd n cd cd') (H : dataWinH jd cd ms n) : dataWinH jd cd' ms n := by
  intro K hK jm cm js hs he hm
  have hcd := hS.2 K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  exact H K (fun c hc => by
    rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h) jm cm js hs he (by rw [← hS.1 K go!"member"]; exact hm)

/-- **The claim of a directory's `DirCl` that holds `.touch`**: its names (`.except []` of a whole claim; at a split,
the side of `.touch`). -/
def _root_.Perennial.EtcdGrove.DirCl.touchN : DirCl → NameSet
  | .whole _ => .except []
  | .split y _ _ => if y = go!".touch" then .only [y] else .except [y]

/-- That claim's history. -/
def _root_.Perennial.EtcdGrove.DirCl.touchH : DirCl → NamesH
  | .whole h => h
  | .split y h1 h2 => if y = go!".touch" then h1 else h2

/-- The `DirCl` with that claim's history set to `h`. -/
def _root_.Perennial.EtcdGrove.DirCl.setTouch : DirCl → NamesH → DirCl
  | .whole _, h => .whole h
  | .split y h1 h2, h => if y = go!".touch" then .split y h h2 else .split y h1 h

theorem _root_.Perennial.EtcdGrove.DirCl.touchN_mem (cm : DirCl) : cm.touchN.Mem go!".touch" := by
  cases cm with
  | whole h => simp [DirCl.touchN, NameSet.Mem]
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp [DirCl.touchN, NameSet.Mem]
    · simp only [DirCl.touchN, hy, ↓reduceIte, NameSet.Mem, List.mem_singleton]
      exact fun h => hy h.symm

theorem _root_.Perennial.EtcdGrove.DirCl.setTouch_touchH (cm : DirCl) : cm.setTouch cm.touchH = cm := by
  cases cm with
  | whole h => rfl
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp only [DirCl.setTouch, DirCl.touchH, ↓reduceIte]
    · simp only [DirCl.setTouch, DirCl.touchH, hy, ↓reduceIte]

theorem _root_.Perennial.EtcdGrove.DirCl.setTouch_val_touch (j : Ino) (K : Nat → Prop) (cm : DirCl) (h : NamesH) :
    (cm.setTouch h).val j K go!".touch" = h.valAfter j K go!".touch" := by
  cases cm with
  | whole _ => rfl
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp only [DirCl.setTouch, DirCl.val, ↓reduceIte]
    · have hy' : ¬ go!".touch" = y := fun e => hy e.symm
      simp only [DirCl.setTouch, DirCl.val, hy, hy', ↓reduceIte]

theorem _root_.Perennial.EtcdGrove.DirCl.val_touch (j : Ino) (K : Nat → Prop) (cm : DirCl) :
    cm.val j K go!".touch" = cm.touchH.valAfter j K go!".touch" := by
  have h := DirCl.setTouch_val_touch j K cm cm.touchH
  rw [DirCl.setTouch_touchH] at h
  exact h

theorem _root_.Perennial.EtcdGrove.DirCl.setTouch_val_ne (j : Ino) (K : Nat → Prop) (cm : DirCl) (h h' : NamesH) (b : GoString)
    (hb : b ≠ go!".touch") (hv : h'.valAfter j K b = h.valAfter j K b) :
    (cm.setTouch h').val j K b = (cm.setTouch h).val j K b := by
  cases cm with
  | whole _ => exact hv
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp only [DirCl.setTouch, DirCl.val, ↓reduceIte, hb]
    · by_cases hby : b = y
      · simp [DirCl.setTouch, DirCl.val, hy, hby]
      · simp [DirCl.setTouch, DirCl.val, hy, hby, hv]

/-- The claims of `setTouch h` are covered by those of `setTouch h'` when `h'` extends `h`. -/
theorem _root_.Perennial.EtcdGrove.DirCl.setTouch_hs_sub (cm : DirCl) (h h' : NamesH)
    (hsub : ∀ y, y ∈ h.ents → y ∈ h'.ents) :
    ∀ hh ∈ (cm.setTouch h).hs, ∃ hh' ∈ (cm.setTouch h').hs, ∀ y, y ∈ hh.ents → y ∈ hh'.ents := by
  intro hh hm
  cases cm with
  | whole h0 =>
    simp only [DirCl.setTouch, DirCl.hs, List.mem_singleton] at hm ⊢
    rw [hm]
    exact ⟨h', rfl, hsub⟩
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp only [DirCl.setTouch, ↓reduceIte, DirCl.hs, List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢
      rcases hm with hm | hm <;> rw [hm]
      · exact ⟨h', Or.inl rfl, hsub⟩
      · exact ⟨h2, Or.inr rfl, fun _ x => x⟩
    · simp only [DirCl.setTouch, hy, ↓reduceIte, DirCl.hs, List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢
      rcases hm with hm | hm <;> rw [hm]
      · exact ⟨h1, Or.inl rfl, fun _ x => x⟩
      · exact ⟨h', Or.inr rfl, hsub⟩

/-- An entry not writing `b` leaves `valAfter` as it was. -/
theorem valAfter_log_nw (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hw : ¬ e.op.Writes j b) :
    (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  simp [hw]

/-- After a logged entry, a name holds what it held, or what the entry left. -/
theorem valAfter_log_or (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) :
    (h.log x e c).valAfter j K b = h.valAfter j K b ∨ (h.log x e c).valAfter j K b = c !! b := by
  classical
  by_cases hk : K x ∧ e.op.Writes j b
  · exact .inr (valAfter_log_of h j K b x e c hk.1 hk.2)
  · left
    unfold NamesH.valAfter NamesH.log
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    simp [hk]

/-- `dataLeftHA` across a step of `member`'s claims writing only `.touch`, with no directory there. -/
theorem dataLeftHA_touch {jd jm : Ino} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {n : Nat} {blank : Bool}
    (hV1 : ∀ K b, b ≠ go!".touch" → cm'.val jm K b = cm.val jm K b)
    (hV2 : ∀ K, cm'.val jm K go!".touch" = cm.val jm K go!".touch" ∨ touchP (cm'.val jm K))
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cm'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataLeftHA jd cd (some (jm, cm, ss)) n blank) : dataLeftHA jd cd (some (jm, cm', ss)) n blank := by
  intro K hK
  have hcm := hH K (fun c hc => hK c (dataHs_cm_memT cd cm' jm ss c hc))
  have H0 := H K (fun c hc => by
    rcases dataHs_mem_cmT cd cm cm' jm ss c hc with h | h
    · exact hcm c h
    · exact hK c h)
  obtain ⟨h1, h2, h3⟩ := H0
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm0, cm0, ss0, hms, hm, h4, h5, h6⟩
  · exact .inl h3
  · right
    simp only [Option.some.injEq, Prod.mk.injEq] at hms
    obtain ⟨e1, e2, e3⟩ := hms
    subst jm0 cm0 ss0
    refine ⟨jm, cm', ss, rfl, hm, ?_, ?_, ?_⟩
    · intro b hb
      by_cases hbt : b = go!".touch"
      · subst hbt; simp
      · rw [hV1 K b hbt] at hb; exact h4 b hb
    · rcases hV2 K with e | e
      · unfold touchP at h5 ⊢
        rw [e]; exact h5
      · exact e
    · have hs : go!"snap" ≠ go!".touch" := by decide
      rw [hV1 K _ hs]; exact h6

/-- `dataGoneTie` across such a step. -/
theorem dataGoneTie_touch {jd jm : Ino} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {n : Nat} {d : DataAbs}
    (hV1 : ∀ K b, b ≠ go!".touch" → cm'.val jm K b = cm.val jm K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cm'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataGoneTie jd cd (some (jm, cm, ss)) n d) : dataGoneTie jd cd (some (jm, cm', ss)) n d := by
  intro K hK hg
  have hcm := hH K (fun c hc => hK c (dataHs_cm_memT cd cm' jm ss c hc))
  refine H K (fun c hc => ?_) ?_
  · rcases dataHs_mem_cmT cd cm cm' jm ss c hc with h | h
    · exact hcm c h
    · exact hK c h
  · rcases ss with _ | ⟨js, hs⟩
    · exact True.intro
    · have hsn : go!"snap" ≠ go!".touch" := by decide
      simp only [dataDbGoneK] at hg ⊢
      rw [hV1 K _ hsn] at hg
      exact hg

/-- `dataMsTie` across such a step. -/
theorem dataMsTie_touch {jd jm : Ino} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hV1 : ∀ K b, b ≠ go!".touch" → cm'.val jm K b = cm.val jm K b)
    (H : dataMsTie jd cd (some (jm, cm, ss))) : dataMsTie jd cd (some (jm, cm', ss)) := by
  intro jm0 cm0 ss0 he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3⟩ := he
  subst jm0 cm0 ss0
  obtain ⟨h1, h2⟩ := H jm cm ss rfl
  refine ⟨h1, fun js hs hss => ?_⟩
  rw [hV1 (fun _ => True) go!"snap" (by decide)]
  exact h2 js hs hss

/-- **A lent probe step on a claim of `member`** (`touchOk`) keeps the `.first` body's crash facts. -/
theorem dataTouch_step {jd jm : Ino} {cd cm0 : DirCl} {ss : Option (Ino × NamesH)} {n : Nat} {blank : Bool}
    {d : DataAbs} {h h' : NamesH} (hok : touchOk jm h h')
    (H : dataGoneTie jd cd (some (jm, cm0.setTouch h, ss)) n d ∧
      dataLeftHA jd cd (some (jm, cm0.setTouch h, ss)) n blank ∧ dataMsTie jd cd (some (jm, cm0.setTouch h, ss))) :
    dataGoneTie jd cd (some (jm, cm0.setTouch h', ss)) n d ∧
      dataLeftHA jd cd (some (jm, cm0.setTouch h', ss)) n blank ∧ dataMsTie jd cd (some (jm, cm0.setTouch h', ss)) := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, hnd⟩
  · rw [hh]; exact H
  subst hh
  have hV1 : ∀ K b, b ≠ go!".touch" →
      (cm0.setTouch (h.log x e c)).val jm K b = (cm0.setTouch h).val jm K b :=
    fun K b hb => DirCl.setTouch_val_ne jm K cm0 h _ b hb
      (valAfter_log_nw h jm K b x e c (fun hw => hb (hwr b hw)))
  have hV2 : ∀ K, (cm0.setTouch (h.log x e c)).val jm K go!".touch" = (cm0.setTouch h).val jm K go!".touch" ∨
      touchP ((cm0.setTouch (h.log x e c)).val jm K) := by
    intro K
    unfold touchP
    rw [DirCl.setTouch_val_touch, DirCl.setTouch_val_touch]
    rcases valAfter_log_or h jm K go!".touch" x e c with hv | hv
    · exact .inl hv
    · right
      rw [hv]
      rcases hc : c !! go!".touch" with _ | nd
      · exact .inl rfl
      · cases nd with
        | file i => exact .inr ⟨i, rfl⟩
        | dir J' => exact absurd hc (hnd J')
  have hH : ∀ K : Nat → Prop, (∀ c' ∈ (cm0.setTouch (h.log x e c)).hs, ∀ y e' E, (y, e', E) ∈ c'.ents → y < n → K y) →
      ∀ c' ∈ (cm0.setTouch h).hs, ∀ y e' E, (y, e', E) ∈ c'.ents → y < n → K y := by
    intro K hK c' hc' y e' E hy hyn
    obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cm0 h (h.log x e c)
      (fun y hy => by simp [NamesH.log, hy]) c' hc'
    exact hK c'' hc'' y e' E (hsub _ hy) hyn
  exact ⟨dataGoneTie_touch hV1 hH H.1, dataLeftHA_touch hV1 hV2 hH H.2.1, dataMsTie_touch hV1 H.2.2⟩

/-- (window) `dataWinH` across a step of `member`'s claims that changes no name but `.touch`. -/
theorem dataWinH_touch {jd jm : Ino} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → cm'.val jm K b = cm.val jm K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cm'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataWinH jd cd (some (jm, cm, ss)) n) : dataWinH jd cd (some (jm, cm', ss)) n := by
  intro K hK jm0 cm0 js hs he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he; subst h1 h2 h3
  have hcm := hH K (fun c hc => hK c (dataHs_cm_memT cd cm' jm _ c hc))
  refine H K (fun c hc => ?_) jm cm js hs rfl hm ?_
  · rcases dataHs_mem_cmT cd cm cm' jm _ c hc with h | h
    · exact hcm c h
    · exact hK c h
  · rw [← hV1 K go!"snap" (by decide)]; exact hsn

/-- (window) **A lent probe step on a claim of `member`** keeps the window's crash shape. -/
theorem dataWinH_step {jd jm : Ino} {cd cm0 : DirCl} {ss : Option (Ino × NamesH)} {n : Nat}
    {h h' : NamesH} (hok : touchOk jm h h') (H : dataWinH jd cd (some (jm, cm0.setTouch h, ss)) n) :
    dataWinH jd cd (some (jm, cm0.setTouch h', ss)) n := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, -⟩
  · rw [hh]; exact H
  subst hh
  refine dataWinH_touch (fun K b hb => DirCl.setTouch_val_ne jm K cm0 h _ b hb
      (valAfter_log_nw h jm K b x e c (fun hw => hb (hwr b hw)))) ?_ H
  intro K hK c' hc' y e' E hy hyn
  obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cm0 h (h.log x e c)
    (fun y hy => by simp [NamesH.log, hy]) c' hc'
  exact hK c'' hc'' y e' E (hsub _ hy) hyn

/-- (window, the lead's (c)) `dataWinK` for the data directory's claims changed to the same. -/
theorem dataWinK_cd {jd : Ino} {n x : Nat} {cd cd' : DirCl} {ms : DataSub}
    (hS : DirCl.Same jd n cd cd') (H : dataWinK jd cd ms n x) : dataWinK jd cd' ms n x := by
  intro K hK jm cm js hs he hm hsn
  have hcd := hS.2 K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  refine H K (fun c hc => ?_) jm cm js hs he (by rw [← hS.1 K go!"member"]; exact hm) hsn
  rcases dataHs_mem_cdT cd cd' ms c hc with h | h
  · exact hcd c h
  · exact hK c h

/-- (window) `dataWinK` across a step of the data directory's claims writing `.touch` only. -/
theorem dataWinK_touchD {jd : Ino} {n x : Nat} {cd cd' : DirCl} {ms : DataSub}
    (hV1 : ∀ K b, b ≠ go!".touch" → cd'.val jd K b = cd.val jd K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cd'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataWinK jd cd ms n x) : dataWinK jd cd' ms n x := by
  intro K hK jm cm js hs he hm hsn
  have hcd := hH K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  refine H K (fun c hc => ?_) jm cm js hs he (by rw [← hV1 K go!"member" (by decide)]; exact hm) hsn
  rcases dataHs_mem_cdT cd cd' ms c hc with h | h
  · exact hcd c h
  · exact hK c h

/-- (window) `dataWinK` across a step of `member`'s claims writing `.touch` only. -/
theorem dataWinK_touch {jd jm : Ino} {n x : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hV1 : ∀ K b, b ≠ go!".touch" → cm'.val jm K b = cm.val jm K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cm'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataWinK jd cd (some (jm, cm, ss)) n x) : dataWinK jd cd (some (jm, cm', ss)) n x := by
  intro K hK jm0 cm0 js hs he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hcm := hH K (fun c hc => hK c (dataHs_cm_memT cd cm' jm (some (js, hs)) c hc))
  refine H K (fun c hc => ?_) jm cm js hs rfl hm (by rw [← hV1 K go!"snap" (by decide)]; exact hsn)
  rcases dataHs_mem_cmT cd cm cm' jm (some (js, hs)) c hc with h | h
  · exact hcm c h
  · exact hK c h

/-- (window) `dataWinK` across a lent probe step of `member`'s claims (`touchOk`). -/
theorem dataWinK_step {jd jm : Ino} {cd cm0 : DirCl} {ss : Option (Ino × NamesH)} {n x : Nat}
    {h h' : NamesH} (hok : touchOk jm h h') (H : dataWinK jd cd (some (jm, cm0.setTouch h, ss)) n x) :
    dataWinK jd cd (some (jm, cm0.setTouch h', ss)) n x := by
  rcases hok with hh | ⟨y, e, c, hh, -, -, hwr, -, -⟩
  · rw [hh]; exact H
  subst hh
  refine dataWinK_touch (fun K b hb => DirCl.setTouch_val_ne jm K cm0 h _ b hb
      (valAfter_log_nw h jm K b y e c (fun hw => hb (hwr b hw)))) ?_ H
  intro K hK c' hc' y' e' E hy hyn
  obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cm0 h (h.log y e c)
    (fun z hz => by simp [NamesH.log, hz]) c' hc'
  exact hK c'' hc'' y' e' E (hsub _ hy) hyn

/-- (window) `dataWinK` across a lent probe step of the data directory's claims (`touchOk`). -/
theorem dataWinK_stepD {jd : Ino} {cd0 : DirCl} {ms : DataSub} {n x : Nat}
    {h h' : NamesH} (hok : touchOk jd h h') (H : dataWinK jd (cd0.setTouch h) ms n x) :
    dataWinK jd (cd0.setTouch h') ms n x := by
  rcases hok with hh | ⟨y, e, c, hh, -, -, hwr, -, -⟩
  · rw [hh]; exact H
  subst hh
  refine dataWinK_touchD (fun K b hb => DirCl.setTouch_val_ne jd K cd0 h _ b hb
      (valAfter_log_nw h jd K b y e c (fun hw => hb (hwr b hw)))) ?_ H
  intro K hK c' hc' y' e' E hy hyn
  obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cd0 h (h.log y e c)
    (fun z hz => by simp [NamesH.log, hz]) c' hc'
  exact hK c'' hc'' y' e' E (hsub _ hy) hyn

/-- `dataJsTouchOnly` reads only the snapshot directory's part of the row. -/
theorem dataJsTouchOnly_cm {jd jd' jm : Ino} {cd cd' cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    {Dd Dd' : backend.Data}
    (h : dataJsTouchOnly ((jd, cd, (some (jm, cm, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)) :
    dataJsTouchOnly ((jd', cd', (some (jm, cm', ss) : DataSub), Dd') : Ino × DirCl × DataSub × backend.Data) := by
  intro jm0 cm0 js hs hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  exact h jm cm js hs (by rw [hx.2.2])

theorem DataSub.snapMade_cm (jm : Ino) (cm cm' : DirCl) (ss : Option (Ino × NamesH)) :
    DataSub.snapMade (some (jm, cm, ss)) = DataSub.snapMade (some (jm, cm', ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> rfl

theorem nameOk_memberT : NameOk go!"member" := by unfold NameOk; decide

/-- The empty history (the probe lender of a new directory names its claim's `DirCl` through it). -/
def dataNh0 : NamesH := ⟨∅, [], ∅⟩

/-- **The leftover probe file of `member`** (H7's ruling 2026-12-09: a premise of hTM, which whoever discharges `S.Fd`
owes): the entry `member/.touch` names now (at code's row `x`; none before `member` is made). `IsDirWriteable` creates
and removes it (client/pkg/fileutil/fileutil.go:36-45: `os.WriteFile(f, []byte(""), PrivateFileMode)`, then
`os.Remove(f)`), so a crash between the two leaves the file, whose ownership (`WalFs.tmpEnt`, the whole file) the probe
of the next `TouchDirAll(member)` takes. -/
def dataMTouch (x : Ino × DirCl × DataSub × backend.Data) : Option Node :=
  match x.2.2.1 with
  | some (jm, cm, _) => cm.val jm (fun _ => True) go!".touch"
  | none => none

end pure2

/-! ## Part 2: the store's lends -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem dataN_sub_osAuMaskT : (↑dataN : CoPset) ⊆ Fs.osAuMask := by
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

theorem osShN_sub_noDataT : (↑Fs.osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h2 q ⟨hn, hq⟩⟩

/-- A spine's path is a clean absolute path. -/
theorem osPathS_cleanAbsT (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) :
    osPathS (GF := GF) R d dq j ⊢ osPathS R d dq j ∗ ⌜filepath.CleanAbs d⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro; exact WalFs.cleanAbs_joinPath hR hr hcs

theorem _root_.Perennial.EtcdGrove.DirCl.own_splitT (j : Ino) (q : Qp) (x : GoString) (h1 h2 : NamesH) :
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

/-- The claims of `cm` other than the one holding `.touch`. -/
def _root_.Perennial.EtcdGrove.DirCl.touchRest (j : Ino) (q : Qp) : DirCl → IProp GF
  | .whole _ => iprop(emp)
  | .split y h1 h2 => if y = go!".touch" then osNames j (.except [y]) (DFrac.own q) h2
      else osNames j (.only [y]) (DFrac.own q) h1

theorem _root_.Perennial.EtcdGrove.DirCl.own_setTouch (j : Ino) (q : Qp) (cm : DirCl) (h : NamesH) :
    (cm.setTouch h).own (GF := GF) j q ⊣⊢ osNames j cm.touchN (DFrac.own q) h ∗ cm.touchRest j q := by
  cases cm with
  | whole h0 =>
    simp only [DirCl.setTouch, DirCl.touchN, DirCl.touchRest]
    constructor
    · iintro H
      ihave H := (DirCl.own_whole j q h).1 $$ H
      isplitl [H]
      · iexact H
      · iempintro
    · iintro ⟨H, -⟩
      iapply (DirCl.own_whole j q h).2
      iexact H
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp only [DirCl.setTouch, DirCl.touchN, DirCl.touchRest, ↓reduceIte]
      exact DirCl.own_splitT j q _ h h2
    · simp only [DirCl.setTouch, DirCl.touchN, DirCl.touchRest, hy, ↓reduceIte]
      exact (DirCl.own_splitT j q y h1 h).trans sep_comm

theorem _root_.Perennial.EtcdGrove.DirCl.own_touch (j : Ino) (q : Qp) (cm : DirCl) :
    cm.own (GF := GF) j q ⊣⊢ osNames j cm.touchN (DFrac.own q) cm.touchH ∗ cm.touchRest j q := by
  have h := DirCl.own_setTouch (GF := GF) j q cm cm.touchH
  rw [DirCl.setTouch_touchH] at h
  exact h

theorem _root_.Perennial.EtcdGrove.DirCl.touchRest_setTouch (j : Ino) (q : Qp) (cm : DirCl) (h : NamesH) :
    (cm.setTouch h).touchRest (GF := GF) j q = cm.touchRest j q := by
  cases cm with
  | whole _ => rfl
  | split y h1 h2 =>
    by_cases hy : y = go!".touch"
    · subst hy
      simp only [DirCl.setTouch, DirCl.touchRest, ↓reduceIte]
    · simp only [DirCl.setTouch, DirCl.touchRest, hy, ↓reduceIte]

/-- (#92 R1′, the made-row touch lenders) **The body's half of the data directory's claim holding `.touch`, lent**
out of `dataRowOwn` (out of `DirCl.ownX` at a made row: the claim beside the split name is at `½`), given back at any
history. At a made row the split name is not `.touch` (the row's split is at `member`). -/
theorem dataRowOwn_lendT (ms : DataSub) (jd : Ino) (cd0 : DirCl) (h : NamesH)
    (hcd : ∀ y h1 h2, cd0 = DirCl.split y h1 h2 → y = go!".touch" → DataSub.snapMade ms = false) :
    dataRowOwn (GF := GF) ms jd (cd0.setTouch h) ⊢ osNames jd cd0.touchN (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, osNames jd cd0.touchN (DFrac.own (1 : Qp).half) h' -∗ dataRowOwn ms jd (cd0.setTouch h') := by
  unfold dataRowOwn
  cases hm : DataSub.snapMade ms
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H
    icases (DirCl.own_setTouch jd _ cd0 h).1 $$ H with ⟨Hn, Hr⟩
    iframe Hn
    iintro %h' Hn'
    iapply (DirCl.own_setTouch jd _ cd0 h').2
    iframe Hn' Hr
  · simp only [↓reduceIte]
    cases cd0 with
    | whole h0 =>
      simp only [DirCl.setTouch, DirCl.touchN, DirCl.ownX]
      iintro ⟨%qx, H⟩
      iframe H
      iintro %h' H'
      iexists qx; iexact H'
    | split y h1 h2 =>
      have hy : y ≠ go!".touch" := fun e => by have := hcd y h1 h2 rfl e; rw [hm] at this; cases this
      simp only [DirCl.setTouch, DirCl.touchN, DirCl.ownX, hy, ↓reduceIte]
      iintro ⟨%qx, H1, H2⟩
      iframe H2
      iintro %h' H'
      iexists qx; iframe H1 H'

/-- (#92 R1′) **The body's half of the member directory's claim holding `.touch`, lent** out of `dataSubRowF` at any
window flag and any row (out of `DirCl.ownX` at a made row out of the window), given back at any history. -/
theorem dataSubRowF_lendT (w : Bool) (jm : Ino) (cm0 : DirCl) (ss : Option (Ino × NamesH)) (h : NamesH)
    (hcm : ∀ y h1 h2, cm0 = DirCl.split y h1 h2 → y = go!".touch" → ss = none) :
    dataSubRowF (GF := GF) w (some (jm, cm0.setTouch h, ss)) ⊢
      osNames jm cm0.touchN (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, osNames jm cm0.touchN (DFrac.own (1 : Qp).half) h' -∗
        dataSubRowF w (some (jm, cm0.setTouch h', ss)) := by
  cases w
  · rcases ss with _ | ⟨js, hs⟩
    · simp only [dataSubRowF, dataSubRowA, Bool.false_eq_true, ↓reduceIte]
      iintro H
      icases (DirCl.own_setTouch jm _ cm0 h).1 $$ H with ⟨Hn, Hr⟩
      iframe Hn
      iintro %h' Hn'
      iapply (DirCl.own_setTouch jm _ cm0 h').2
      iframe Hn' Hr
    · simp only [dataSubRowF, dataSubRowA, Bool.false_eq_true, ↓reduceIte]
      cases cm0 with
      | whole h0 =>
        simp only [DirCl.setTouch, DirCl.touchN, DirCl.ownX]
        iintro ⟨⟨%qx, H⟩, Hd⟩
        iframe H
        iintro %h' H'
        iframe Hd
        iexists qx; iexact H'
      | split y h1 h2 =>
        have hy : y ≠ go!".touch" := fun e => by have := hcm y h1 h2 rfl e; cases this
        simp only [DirCl.setTouch, DirCl.touchN, DirCl.ownX, hy, ↓reduceIte]
        iintro ⟨⟨%qx, H1, H2⟩, Hd⟩
        iframe H2
        iintro %h' H'
        iframe Hd
        iexists qx; iframe H1 H'
  · rcases ss with _ | ⟨js, hs⟩
    · simp only [dataSubRowF, dataSubClaims, ↓reduceIte, DataSub.snapMade]
      iintro ⟨%hf, -⟩
      exact absurd hf (by simp)
    · simp only [dataSubRowF, dataSubClaims, ↓reduceIte, DataSub.snapMade]
      iintro ⟨%hmk, Hc, Hj⟩
      icases (DirCl.own_setTouch jm _ cm0 h).1 $$ Hc with ⟨Hn, Hr⟩
      iframe Hn
      iintro %h' Hn'
      isplitr; · ipureintro; exact hmk
      iframe Hj
      iapply (DirCl.own_setTouch jm _ cm0 h').2
      iframe Hn' Hr

theorem dataSubRowA_mk (e : Bool) (q qs : Qp) (jm : Ino) (cm : DirCl) :
    cm.own (GF := GF) jm q ⊢ dataSubRowA e q qs (some (jm, cm, none)) := .rfl

theorem dataDbFirst_cm (c : DataN) (g : DataG) (blank : Bool) (jm : Ino) (cm cm' : DirCl)
    (ss : Option (Ino × NamesH)) (n : Nat) (Dd : backend.Data) :
    dataDbFirst (GF := GF) c g blank (some (jm, cm, ss)) n Dd ⊢ dataDbFirst c g blank (some (jm, cm', ss)) n Dd := by
  rcases ss with _ | ⟨js, hs⟩ <;> exact .rfl

theorem dataDbFirst_mk (c : DataN) (g : DataG) (blank : Bool) (J : Ino) (cm : DirCl) (n : Nat) (Dd : backend.Data) :
    dataDbFirst (GF := GF) c g blank none n Dd ⊢ dataDbFirst c g blank (some (J, cm, none)) n Dd := .rfl

/-- (window) **The window's `db` row carried to new claims** keeping `dataWinK` (the row itself reads only `js`'s
claim, unchanged). -/
theorem dataDbFirstF_carry (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd jd' : Ino) (cd cd' : DirCl)
    (jm : Ino) (cm cm' : DirCl) (ss : Option (Ino × NamesH)) (n : Nat) (Dd : backend.Data)
    (hW : ∀ x, dataWinK jd cd (some (jm, cm, ss)) n x → dataWinK jd' cd' (some (jm, cm', ss)) n x) :
    dataDbFirstF (GF := GF) w c g blank jd cd (some (jm, cm, ss)) n Dd ⊢
      dataDbFirstF w c g blank jd' cd' (some (jm, cm', ss)) n Dd := by
  rcases w with _ | _
  · exact dataDbFirst_cm c g blank jm cm cm' ss n Dd
  rcases ss with _ | ⟨js, hs⟩
  · exact .rfl
  unfold dataDbFirstF
  iintro ⟨%x, %hp, Hk, Hr⟩
  iexists x
  iframe Hk Hr
  ipureintro; exact hW x hp

/-- (window) The data directory's claims changed alone. -/
theorem dataDbFirstF_cd (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd cd' : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data)
    (hW : ∀ x, dataWinK jd cd ms n x → dataWinK jd cd' ms n x) :
    dataDbFirstF (GF := GF) w c g blank jd cd ms n Dd ⊢ dataDbFirstF w c g blank jd cd' ms n Dd := by
  rcases ms with _ | ⟨jm, cm, ss⟩
  · rcases w with _ | _ <;> exact .rfl
  exact dataDbFirstF_carry w c g blank jd jd cd cd' jm cm cm ss n Dd hW

/-- (window) Before the snapshot directory is made, the row is `dataDbFirst` at every flag. -/
theorem dataDbFirstF_noSs (w : Bool) (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub)
    (n : Nat) (Dd : backend.Data) (h : ∀ jm cm js hs, ms ≠ some (jm, cm, some (js, hs))) :
    dataDbFirstF (GF := GF) w c g blank jd cd ms n Dd = dataDbFirst c g blank ms n Dd := by
  rcases w with _ | _
  · rfl
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · rfl
  · rfl
  · exact absurd rfl (h jm cm js hs)

theorem dataSnapsW_eq (c : DataN) (g : DataG) (w : Bool) {m1 m2 : Bool} (h : m1 = m2) :
    dataSnapsW (GF := GF) c g w m1 ⊢ dataSnapsW c g w m2 := by
  subst h; exact .rfl

theorem dataSnapsB_eq (c : DataN) (g : DataG) {m1 m2 : Bool} (h : m1 = m2) :
    dataSnapsB (GF := GF) c g m1 ⊢ dataSnapsB c g m2 := by
  subst h; exact .rfl

theorem isDataStore_sharedInv (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) :
    isDataStore c cl g γt ⊢ osSharedInv c.R := by
  iintro #Hs
  iunfold isDataStore at Hs
  icases Hs with ⟨-, #HH⟩
  iunfold dataH at HH
  icases HH with ⟨#Hsi, -⟩
  iexact Hsi

/-- **The store at `.first`, opened at a step** (`notCrashed` refutes the crashed side; code's half of the view at
`.first` fixes the sub-state), with its closing. -/
theorem dataFirstAcc (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (E : CoPset) (hE : ↑dataN ⊆ E)
    (Jv iv : Ino) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) ={E, E \ ↑dataN}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ∃ d : DataAbs, dataBodyAt c cl g d .first ∗
        (dataBodyAt c cl g d .first ={E \ ↑dataN, E}=∗ True) := by
  iintro #Hs Hnc Hvw
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d, Hw, %ph, Hbody⟩
  icases dataBody_view c cl g d ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hvw Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  imodintro
  iframe Hnc Hvw
  iexists d
  iframe Hbody
  iintro Hb
  iapply Hclose
  inext
  ileft
  iunfold dataRep
  iexists d
  iframe Hw
  iexists DataPh.first
  iexact Hb

/-- ((b′), d26b 2026-12-11) `dataMkDur` for the data directory's claims changed to the same. -/
theorem dataMkDur_cd {jd : Ino} {n : Nat} {cd cd' : DirCl} {ms : DataSub}
    (hS : DirCl.Same jd n cd cd') (H : dataMkDur jd cd ms n) : dataMkDur jd cd' ms n := by
  intro K hK jm cm js hs he
  have hcd := hS.2 K (fun c hc => hK c (dataHs_cd_memT cd' ms c hc))
  obtain ⟨h1, h2⟩ := H K (fun c hc => by
    rcases dataHs_mem_cdT cd cd' ms c hc with h | h
    · exact hcd c h
    · exact hK c h) jm cm js hs he
  exact ⟨(hS.1 K go!"member").trans h1, h2⟩

/-- ((b′), d26b 2026-12-11) `dataMkDur` across a step of `member`'s claims that changes no name but `.touch`. -/
theorem dataMkDur_touch {jd jm : Ino} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → cm'.val jm K b = cm.val jm K b)
    (hH : ∀ K : Nat → Prop, (∀ c ∈ cm'.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
      ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y)
    (H : dataMkDur jd cd (some (jm, cm, ss)) n) : dataMkDur jd cd (some (jm, cm', ss)) n := by
  intro K hK jm0 cm0 js hs he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he; subst h1 h2 h3
  have hcm := hH K (fun c hc => hK c (dataHs_cm_memT cd cm' jm _ c hc))
  obtain ⟨e1, e2⟩ := H K (fun c hc => by
    rcases dataHs_mem_cmT cd cm cm' jm _ c hc with h | h
    · exact hcm c h
    · exact hK c h) jm cm js hs rfl
  exact ⟨e1, (hV1 K go!"snap" (by decide)).trans e2⟩

/-- ((b′), d26b 2026-12-11) **A lent probe step on a claim of `member`** keeps `dataMkDur`. -/
theorem dataMkDur_step {jd jm : Ino} {cd cm0 : DirCl} {ss : Option (Ino × NamesH)} {n : Nat}
    {h h' : NamesH} (hok : touchOk jm h h') (H : dataMkDur jd cd (some (jm, cm0.setTouch h, ss)) n) :
    dataMkDur jd cd (some (jm, cm0.setTouch h', ss)) n := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, -⟩
  · rw [hh]; exact H
  subst hh
  refine dataMkDur_touch (fun K b hb => DirCl.setTouch_val_ne jm K cm0 h _ b hb
      (valAfter_log_nw h jm K b x e c (fun hw => hb (hwr b hw)))) ?_ H
  intro K hK c' hc' y e' E hy hyn
  obtain ⟨c'', hc'', hsub⟩ := DirCl.setTouch_hs_sub cm0 h (h.log x e c)
    (fun y hy => by simp [NamesH.log, hy]) c' hc'
  exact hK c'' hc'' y e' E (hsub _ hy) hyn

/-- **The `.first` body's row, lent with its closing**: the claims of `jd` and `member`, the row state's half and the
rows reading `ms` (`dataDbFirst`, `dataSnapsB`), with the crash facts; closed at any new claims and `ms` keeping them.
(window, #92 7608694065) At the body's window flag `w` (`dataDirsF`): its claims below `jd` are `dataSubRowF w`, and in
the window the closing takes the snapshot directory's crash shape (`dataWinH`) too. -/
theorem dataFirst_open (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs)
    (x : Ino × DirCl × DataSub × backend.Data) :
    dataBodyAt c cl g d .first ⊢ ghostVar g.γdr (1 : Qp).half x -∗
      ghostVar g.γdr (1 : Qp).half x ∗ ∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (w : Bool),
      ⌜dataGoneTie jd cd ms n d ∧ dataLeftHA jd cd ms n blank ∧ dataMsTie jd cd ms ∧ (c.dd, jd) ∈ c.R ∧
        cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧ (w = true → dataWinH jd cd ms n) ∧
        (w = false → DataSub.snapMade ms = true → dataMkDur jd cd ms n)⌝ ∗
      dataRowOwn ms jd cd ∗ dataSubRowF w ms ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      dataDbFirstF w c g blank jd cd ms n Dd ∗ dataSnapsW c g w (DataSub.snapMade ms) ∗
      (∀ (cd' : DirCl) (ms' : DataSub),
        ⌜dataGoneTie jd cd' ms' n d ∧ dataLeftHA jd cd' ms' n blank ∧ dataMsTie jd cd' ms' ∧
          (w = true → dataWinH jd cd' ms' n)⌝ -∗
        ⌜w = false → DataSub.snapMade ms' = true → dataMkDur jd cd' ms' n⌝ -∗
        dataRowOwn ms' jd cd' -∗ dataSubRowF w ms' -∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd', ms', Dd) : Ino × DirCl × DataSub × backend.Data) -∗
        dataDbFirstF w c g blank jd cd' ms' n Dd -∗ dataSnapsW c g w (DataSub.snapMade ms') -∗
        dataBodyAt c cl g d .first) := by
  simp only [dataBodyAt]
  iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hlife, Hfl, Hdirs, Hdbf, Hsnaps, Hpd⟩ Hx
  iframe Hx
  obtain ⟨hft, hgone, hmk⟩ := htie
  iunfold dataDirsF at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL, hW⟩ := hdirs
  iexists blank, jd, cd, ms, n, Dd, w
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hR, hcl, hlen, hW, hmk⟩
  iframe Hcd Hsr Hdr Hdbf Hsnaps
  iintro %cd' %ms' %hp %hmk' Hcd Hsr Hdr Hdbf Hsnaps
  obtain ⟨hg', hL', hmt', hW'⟩ := hp
  iexists blank, jd, cd', ms', n, Dd, b, w
  isplitr
  · ipureintro; exact ⟨hft, hg', hmk'⟩
  iframe Hfr Hlife Hfl Hdbf Hsnaps Hpd
  iunfold dataDirsF
  isplitr
  · ipureintro; exact ⟨hR, hrw, hcl, hlen, hL', hW'⟩
  iframe Hcd Hsr Hcn Hdr
  ipureintro; exact hmt'

/-- **`jd`'s claims split at `member`**: the body's half and code's of any `DirCl` (whole, split at `member`, or split
at another name: merged first), the two the same for the crash law. -/
theorem dirCl_toMember (R : Roots) (j : Ino) (cd : DirCl) {E : CoPset} (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv R -∗ cd.own (GF := GF) j (1 : Qp).half -∗ cd.own j (1 : Qp).half ={E}=∗ ∃ h1 h2 : NamesH,
      (DirCl.split go!"member" h1 h2).own j (1 : Qp).half ∗
      osNames j (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 ∗
      osNames j (.except [go!"member"]) (DFrac.own (1 : Qp).half) h2 ∗
      ⌜∀ n, DirCl.Same j n cd (.split go!"member" h1 h2)⌝ := by
  iintro #Hsi Hb Hc
  cases cd with
  | whole h =>
    ihave Hc := (DirCl.own_whole j _ h).1 $$ Hc
    imod DirCl.split_half R j go!"member" h h hE $$ Hsi Hb Hc with ⟨Hb, H1, H2, %hp⟩
    imodintro
    iexists (h.restrict j (.only [go!"member"])), (h.restrict j (.except [go!"member"]))
    iframe Hb H1 H2
    ipureintro; exact hp.2
  | split y h1 h2 =>
    by_cases hy : y = go!"member"
    · subst hy
      icases (DirCl.own_splitT j _ _ h1 h2).1 $$ Hc with ⟨H1, H2⟩
      imodintro
      iexists h1, h2
      iframe Hb H1 H2
      ipureintro; exact fun n => DirCl.same_refl j n _
    · icases (DirCl.own_splitT j _ y h1 h2).1 $$ Hc with ⟨H1, H2⟩
      imod DirCl.merge_half R j y h1 h2 h1 h2 hE $$ Hsi Hb H1 H2 with ⟨%h, Hb, Hc, %hp⟩
      imod DirCl.split_half R j go!"member" h h hE $$ Hsi Hb Hc with ⟨Hb, H1, H2, %hp2⟩
      imodintro
      iexists (h.restrict j (.only [go!"member"])), (h.restrict j (.except [go!"member"]))
      iframe Hb H1 H2
      ipureintro
      exact fun n => DirCl.same_trans (hp.2.2.1 n) (hp2.2 n)

/-- Code's half of `(j, .only [member])` agrees with a `DirCl` split at `member`. -/
theorem dirCl_agreeM (j : Ino) (cd : DirCl) (hm : NamesH) :
    cd.own (GF := GF) j (1 : Qp).half ∗ osNames j (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ⊢
      cd.own j (1 : Qp).half ∗ osNames j (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ∗
      ⌜∀ h1 h2, cd = DirCl.split go!"member" h1 h2 → h1 = hm⌝ := by
  cases cd with
  | whole h =>
    iintro ⟨H1, H2⟩
    iframe H1 H2
    ipureintro
    intro _ _ he
    cases he
  | split y h1 h2 =>
    by_cases hy : y = go!"member"
    · subst hy
      iintro ⟨H, Hm⟩
      icases (DirCl.own_splitT j _ _ h1 h2).1 $$ H with ⟨H1, H2⟩
      icases Fs.osNames_agree j _ _ _ h1 hm $$ H1 Hm with %he
      isplitl [H1 H2]
      · iapply (DirCl.own_splitT j _ _ h1 h2).2
        iframe H1 H2
      iframe Hm
      ipureintro
      intro a b hab
      injection hab with _ e2 _
      rw [← e2]
      exact he
    · iintro ⟨H1, H2⟩
      iframe H1 H2
      ipureintro
      intro a b hab
      injection hab with e1
      exact absurd e1 hy

/-- **Item 1, the prep** (before `TouchDirAll(member)`): the store opened (`notCrashed`), code's row state agreed with
the body's, `jd`'s claims split at `member` on both sides (`dirCl_toMember`, the crash facts carried by `DirCl.Same`),
the row state updated on both halves; `member` absent in code's claim when the row has no member directory
(`dataLeftHA` at the crash keeping every entry, and the claim's coherence), else the row's directory (`dataMsTie`). -/
theorem dataPrepM (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (Jv iv jd : Ino) (cd : DirCl) (ms : DataSub)
    (Dd : backend.Data) (hms : DataSub.snapMade ms = false) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      cd.own jd (1 : Qp).half ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ∃ hm h2 : NamesH,
        ghostVar g.γdr (1 : Qp).half ((jd, DirCl.split go!"member" hm h2, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
        osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ∗
        osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h2 ∗
        ⌜(c.dd, jd) ∈ c.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
          (ms = none → hm.cur !! go!"member" = none) ∧
          (∀ jm cm ss, ms = some (jm, cm, ss) → hm.cur !! go!"member" = some (.dir jm)) ∧
          (DirCl.split go!"member" hm h2).val jd (fun _ => True) go!".touch" =
            cd.val jd (fun _ => True) go!".touch"⌝ := by
  iintro #Hs Hnc Hvw Hdr Hcd
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, hR, hcl, hlen, hW, hmk⟩ := hp
  ihave Hcdb := (dataRowOwn_notMade ms jd cd hms).1 $$ Hcdb
  imod dirCl_toMember c.R jd cd osShN_sub_noDataT $$ Hsi Hcdb Hcd with ⟨%hm, %h2, Hcdb, Hm, He, %hS⟩
  ihave Hcdb := dataRowOwn_of_own ms jd _ $$ Hcdb
  imod Fs.osNames_histCoh c.R jd (.only [go!"member"]) _ hm osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
  imod ghostVar_update_halves ((jd, DirCl.split go!"member" hm h2, ms, Dd) : Ino × DirCl × DataSub × backend.Data)
    g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS' := hS n
  have hp' : dataGoneTie jd (DirCl.split go!"member" hm h2) ms n d ∧
      dataLeftHA jd (DirCl.split go!"member" hm h2) ms n blank ∧ dataMsTie jd (DirCl.split go!"member" hm h2) ms :=
    ⟨dataGoneTie_cd hS' hgone, dataLeftHA_cd hS' hL, dataMsTie_cd hS' hmt⟩
  have hval : (DirCl.split go!"member" hm h2).val jd (fun _ => True) go!"member" = hm.cur !! go!"member" := by
    simp only [DirCl.val, ↓reduceIte]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"member" (by simp [NameSet.Mem])
  have hp4 : dataGoneTie jd (DirCl.split go!"member" hm h2) ms n d ∧
      dataLeftHA jd (DirCl.split go!"member" hm h2) ms n blank ∧ dataMsTie jd (DirCl.split go!"member" hm h2) ms ∧
      (w = true → dataWinH jd (DirCl.split go!"member" hm h2) ms n) :=
    ⟨hp'.1, hp'.2.1, hp'.2.2, fun hw => dataWinH_cd hS' (hW hw)⟩
  ihave Hdbf := dataDbFirstF_cd w c g blank jd cd (DirCl.split go!"member" hm h2) ms n Dd
    (fun _ => dataWinK_cd hS') $$ Hdbf
  ihave Hbody := Hback $$ %(DirCl.split go!"member" hm h2) %ms %hp4 %(fun hw h => dataMkDur_cd hS' (hmk hw h))
    Hcdb Hsr Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw
  iexists hm, h2
  iframe Hdr Hm He
  ipureintro
  refine ⟨hR, hcl, hlen, ?_, ?_, hS'.1 _ _⟩
  · intro hms
    subst hms
    obtain ⟨-, -, h3⟩ := hp'.2.1 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    rcases h3 with ⟨h3, -⟩ | ⟨_, _, _, he, -⟩
    · rw [← hval]; exact h3
    · cases he
  · intro jm cm ss hms
    obtain ⟨h1, -⟩ := hp'.2.2 jm cm ss hms
    rw [← hval]; exact h1

/-- **The probe lender's token** (items 3, 4): code's half of the row state at the row naming `member`'s claims
`cm0.setTouch h` (the probe's claim at `h`, `DirCl.touchN`), `jd`'s claims some `cd'` with `P cd'`, and code's half of
the view at `.first`. -/
def dataLdP (g : DataG) (jd : Ino) (Dd : backend.Data) (jm : Ino) (cm0 : DirCl) (ss : Option (Ino × NamesH))
    (P : DirCl → Prop) (Jv iv : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ cd' : DirCl, ghostVar g.γdr (1 : Qp).half
      ((jd, cd', (some (jm, cm0.setTouch h, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv) ∗ ⌜P cd'⌝)

/-- **The `mkdir` lender's token** (item 2): before the `mkdir`, code's half of the row state at `jd`'s claims split at
`member` (that claim at `h`), no member directory, and code's half of the view; after it (`member` a directory in `h`),
nothing: the halves are `dataLdJM`'s. -/
def dataLdM (g : DataG) (jd : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) (h : NamesH) : IProp GF :=
  iprop((ghostVar g.γdr (1 : Qp).half
      ((jd, DirCl.split go!"member" h h2, (none : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv)) ∨ ⌜∃ J, h.cur !! go!"member" = some (.dir J)⌝)

/-- **The new directory's lender token** (`LdJ`, item 3): the probe token at the row naming the new member directory
`J` with its whole claim, `jd`'s `member` naming `J`. -/
abbrev dataLdJM (g : DataG) (jd : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) (J : Ino) :
    NamesH → IProp GF :=
  dataLdP g jd Dd J (.whole dataNh0) none
    (fun cd' => ∃ hm, cd' = DirCl.split go!"member" hm h2 ∧ hm.cur !! go!"member" = some (.dir J)) Jv iv

/-- **Items 3, 4: the store lends its half of a claim of `member` to a probe** (`touchOk`): per step, the store opened,
the token's row agreed with the body's, the body's half given; at the commit the row state moves to the step's history
on both halves, the crash facts carried (`dataTouch_step`). -/
theorem dataProbeLend (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (jd : Ino) (Dd : backend.Data) (jm : Ino)
    (cm0 : DirCl) (ss : Option (Ino × NamesH)) (P : DirCl → Prop) (Jv iv : Ino) (N : NameSet)
    (hN : cm0.touchN = N) (hcm : ∀ y h1 h2, cm0 = DirCl.split y h1 h2 → y = go!".touch" → ss = none) :
    isDataStore c cl g γt ⊢ osNamesLend jm N (1 : Qp).half (touchOk jm) (dataLdP g jd Dd jm cm0 ss P Jv iv) := by
  subst hN
  iintro #Hs
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iunfold dataLdP at HLd
  icases HLd with ⟨%cd0, Hdr, Hvw, %hP⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
      ((jd, cd0, (some (jm, cm0.setTouch h, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
  rotate_left
  · iframe Hdr Hvw
  iintro !> ⟨Hdr, Hvw⟩
  unfold Fs.osAUncPre
  iintro Hnc
  imod dataFirstAcc c cl g γt Fs.osAuMask dataN_sub_osAuMaskT Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW, hmk⟩ := hp
  icases dataSubRowF_lendT w jm cm0 ss h hcm $$ Hsr with ⟨Hn, Hss⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn]
  · iexact Hn
  iframe Hnc
  isplit
  · -- abort: the body as it was
    iintro Hn
    imod Hmcl with -
    ihave Hsr := Hss $$ %h Hn
    have hp' : dataGoneTie jd cd0 (some (jm, cm0.setTouch h, ss)) n d ∧
        dataLeftHA jd cd0 (some (jm, cm0.setTouch h, ss)) n blank ∧ dataMsTie jd cd0 (some (jm, cm0.setTouch h, ss)) ∧
        (w = true → dataWinH jd cd0 (some (jm, cm0.setTouch h, ss)) n) :=
      ⟨hgone, hL, hmt, hW⟩
    ihave Hbody := Hback $$ %cd0 %(some (jm, cm0.setTouch h, ss)) %hp' %hmk Hcdb Hsr Hdr2 Hdbf Hsnaps
    imod Hcl $$ Hbody with -
    imodintro
    try dsimp only
    iframe Hdr Hvw
  · -- commit: the row at the step's history
    iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod ghostVar_update_halves
      ((jd, cd0, (some (jm, cm0.setTouch (hn o), ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
      g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod Hmcl with -
    have hp3 := dataTouch_step (cm0 := cm0) (ss := ss) hok ⟨hgone, hL, hmt⟩
    have hp' := And.intro hp3.1 (And.intro hp3.2.1 (And.intro hp3.2.2
      (fun hw => dataWinH_step (cm0 := cm0) (ss := ss) hok (hW hw))))
    ihave Hsr := Hss $$ %(hn o) Hn
    ihave Hdbf := dataDbFirstF_carry w c g blank jd jd cd0 cd0 jm (cm0.setTouch h) (cm0.setTouch (hn o)) ss n Dd
      (fun _ => dataWinK_step hok) $$ Hdbf
    ihave Hsnaps := dataSnapsW_eq c g w
      (DataSub.snapMade_cm jm (cm0.setTouch h) (cm0.setTouch (hn o)) ss) $$ Hsnaps
    ihave Hcdb := (dataRowOwn_congr _ _ jd cd0
      (DataSub.snapMade_cm jm (cm0.setTouch h) (cm0.setTouch (hn o)) ss)).1 $$ Hcdb
    ihave Hbody := Hback $$ %cd0 %(some (jm, cm0.setTouch (hn o), ss)) %hp'
      %(fun hw h' => dataMkDur_step (cm0 := cm0) (ss := ss) hok
        (hmk hw ((DataSub.snapMade_cm jm (cm0.setTouch h) (cm0.setTouch (hn o)) ss).trans h'))) Hcdb Hsr Hdr2 Hdbf Hsnaps
    imod Hcl $$ Hbody with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdP
    iexists cd0
    iframe Hdr Hvw
    ipureintro; exact hP

/-- **Item 2: the store lends its half of `(jd, .only [member])` to the `mkdir` of `member`** (`osNamesLendMk`), and
the new directory's half to its probe (`dataProbeLend`). At the commit of a `mkdir` of `J` the body's row moves to
`member` naming `J` with its whole new claim (half the body's, half code's through `mkHalf`), code's half of the row
state with it into `dataLdJM`; the crash facts by part 1 (`mkNew`'s crash value). -/
theorem dataMkLendM (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (jd : Ino) (h2 : NamesH)
    (Dd : backend.Data) (Jv iv : Ino) :
    isDataStore c cl g γt ⊢ osNamesLendMk jd (.only [go!"member"]) (1 : Qp).half go!"member"
      (dataLdM g jd h2 Dd Jv iv) (dataLdJM g jd h2 Dd Jv iv) := by
  iintro #Hs
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hnone HLd
    iunfold dataLdM at HLd
    icases HLd with (⟨Hdr, Hvw⟩ | %hdir)
    rotate_left
    · iexfalso; ipureintro
      obtain ⟨J, hJ⟩ := hdir
      rw [hnone] at hJ
      cases hJ
    iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
        ((jd, DirCl.split go!"member" h h2, (none : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      dataView g (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
    rotate_left
    · iframe Hdr Hvw
    iintro !> ⟨Hdr, Hvw⟩
    unfold Fs.osAUncPre
    iintro Hnc
    imod dataFirstAcc c cl g γt Fs.osAuMask dataN_sub_osAuMaskT Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
    icases dataFirst_open c cl g d _ $$ Hb Hdr with
      ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
    icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨e1, e2, e3, e4⟩ := hxe
    subst jdb cdb msb Ddb
    obtain ⟨hgone, hL, hmt, -, -, -, hW, hmk⟩ := hp
    ihave Hcdb := (dataRowOwn_notMade none jd _ rfl).1 $$ Hcdb
    icases (DirCl.own_splitT jd _ go!"member" h h2).1 $$ Hcdb with ⟨Hm, He⟩
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
    imodintro
    isplitl [Hm]
    · iexact Hm
    iframe Hnc
    icases dataSubRowF_notMade w none rfl $$ Hsr with ⟨%hw0, Hsr⟩
    subst hw0
    have hp0 : dataGoneTie jd (DirCl.split go!"member" h h2) none n d ∧
        dataLeftHA jd (DirCl.split go!"member" h h2) none n blank ∧ dataMsTie jd (DirCl.split go!"member" h h2) none ∧
        (false = true → dataWinH jd (DirCl.split go!"member" h h2) none n) :=
      ⟨hgone, hL, hmt, fun hf => by cases hf⟩
    isplit
    · -- abort: the body as it was
      iintro Hm
      imod Hmcl with -
      ihave Hcdb := (DirCl.own_splitT jd _ go!"member" h h2).2 $$ [Hm He]
      · iframe Hm He
      ihave Hcdb := dataRowOwn_of_own _ jd _ $$ Hcdb
      ihave Hbody := Hback $$ %(DirCl.split go!"member" h h2) %none %hp0 %(fun _ h => by cases h) Hcdb Hsr Hdr2 Hdbf Hsnaps
      imod Hcl $$ Hbody with -
      imodintro
      try dsimp only
      iframe Hdr Hvw
    · iintro %o ⟨Ho, Hn⟩
      rcases o with _ | ⟨x, s, J⟩
      · -- nothing made: the body as it was, the token unchanged
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        imod Hmcl with -
        ihave Hcdb := (DirCl.own_splitT jd _ go!"member" h h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hcdb := dataRowOwn_of_own _ jd _ $$ Hcdb
        ihave Hbody := Hback $$ %(DirCl.split go!"member" h h2) %none %hp0 %(fun _ h => by cases h) Hcdb Hsr Hdr2 Hdbf Hsnaps
        imod Hcl $$ Hbody with -
        imodintro
        isplitl [Hdr Hvw]
        · iunfold dataLdM
          ileft
          iframe Hdr Hvw
        · iempintro
      · -- `member` made at `J`: the new row, code's halves into `dataLdJM`
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJc⟩
        obtain ⟨hJcur, hJnext, hJv⟩ := hJc
        icases (Fs.osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).2 $$ HJ with ⟨HJ1, HJ2⟩
        imod ghostVar_update_halves
          ((jd, DirCl.split go!"member" (mkMemberH jd J s x h) h2, (some (J, DirCl.whole hJ, none) : DataSub), Dd) :
            Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
        imod Hmcl with -
        have hp1 : dataGoneTie jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) n d ∧
            dataLeftHA jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) n blank ∧
            dataMsTie jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) ∧
            (false = true →
              dataWinH jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2) (some (J, DirCl.whole hJ, none)) n) :=
          ⟨dataGoneTie_mkdirM jd J _ _ hJ n d hgone, dataLeftHA_mkdirM jd J h h2 hJ n x s blank hL hJv,
            dataMsTie_mkdirM jd J h h2 hJ x s, fun hf => by cases hf⟩
        have hmcur : (mkMemberH jd J s x h).cur !! go!"member" = some (.dir J) := by
          dsimp only [mkMemberH, NamesH.log]
          rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
          simp
        ihave Hcdb := (DirCl.own_splitT jd _ go!"member" (mkMemberH jd J s x h) h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hcdb := dataRowOwn_of_own _ jd _ $$ Hcdb
        ihave Hsr : iprop(dataSubRowF false (some (J, DirCl.whole hJ, none))) $$ [HJ1]
        · simp only [dataSubRowF, Bool.false_eq_true, ↓reduceIte]
          iapply dataSubRowA_mk false (1 : Qp).half (1 : Qp).half J (DirCl.whole hJ)
          iapply (DirCl.own_whole J _ hJ).2
          iexact HJ1
        ihave Hdbf : iprop(dataDbFirstF false c g blank jd (DirCl.split go!"member" (mkMemberH jd J s x h) h2)
            (some (J, DirCl.whole hJ, none)) n Dd) $$ [Hdbf]
        · iapply dataDbFirstF_of_false; iapply dataDbFirst_mk c g blank J (DirCl.whole hJ) n Dd
          iapply dataDbFirstF_to_false; iexact Hdbf
        ihave Hsnaps := dataSnapsW_eq c g false (m1 := DataSub.snapMade (none : DataSub))
          (m2 := DataSub.snapMade (some (J, DirCl.whole hJ, none))) rfl $$ Hsnaps
        ihave Hbody := Hback $$ %(DirCl.split go!"member" (mkMemberH jd J s x h) h2)
          %(some (J, DirCl.whole hJ, none)) %hp1 %(fun _ h => by cases h) Hcdb Hsr Hdr2 Hdbf Hsnaps
        imod Hcl $$ Hbody with -
        imodintro
        isplitl []
        · iunfold dataLdM
          iright
          ipureintro
          exact ⟨J, by simp [NamesH.log]⟩
        · iexists hJ
          iframe HJ2
          isplitl [Hdr Hvw]
          · unfold dataLdJM dataLdP
            iexists (DirCl.split go!"member" (mkMemberH jd J s x h) h2)
            simp only [DirCl.setTouch]
            iframe Hdr Hvw
            ipureintro
            exact ⟨mkMemberH jd J s x h, rfl, hmcur⟩
          · ipureintro
            exact ⟨hJcur, hJnext⟩
  · iintro !> %J
    ihave H := dataProbeLend c cl g γt jd Dd J (DirCl.whole dataNh0) none
      (fun cd' => ∃ hm, cd' = DirCl.split go!"member" hm h2 ∧ hm.cur !! go!"member" = some (.dir J)) Jv iv
      (.except []) rfl (fun _ _ _ _ _ => rfl) $$ Hs
    iexact H

/-- **After the `mkdir`'s lend: code's claim on `member` is the body's** (the store opened once more, after the call):
the body's half of `jd`'s claims at code's row state agrees with code's half of `(jd, .only [member])`. -/
theorem dataAgreeM (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (Jv iv jd : Ino) (cd : DirCl)
    (ms : DataSub) (Dd : backend.Data) (hm : NamesH) (hms : DataSub.snapMade ms = false) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) hm ∗
      ⌜∀ h1 h2, cd = DirCl.split go!"member" h1 h2 → h1 = hm⌝ := by
  iintro #Hs Hnc Hvw Hdr Hm
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW, hmk⟩ := hp
  ihave Hcdb := (dataRowOwn_notMade ms jd cd hms).1 $$ Hcdb
  ihave Hag := dirCl_agreeM jd cd hm $$ [Hcdb Hm]
  · iframe Hcdb Hm
  icases Hag with ⟨Hcdb, Hm, %hag⟩
  ihave Hcdb := dataRowOwn_of_own ms jd cd $$ Hcdb
  have hp' : dataGoneTie jd cd ms n d ∧ dataLeftHA jd cd ms n blank ∧ dataMsTie jd cd ms ∧
      (w = true → dataWinH jd cd ms n) := ⟨hgone, hL, hmt, hW⟩
  ihave Hbody := Hback $$ %cd %ms %hp' %hmk Hcdb Hsr Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw Hdr Hm
  ipureintro; exact hag

/-- **What `TouchDirAll(member)` leaves for `bootstrapSnapshot`** (`S.Fsn`): the store, and code's side at a row naming
the member directory. -/
def dataFsnM (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ ∃ x : Ino × DirCl × DataSub × backend.Data, dataCodeFx c g d x ∗
    ⌜∃ jm cm, x.2.2.1 = some (jm, cm, none) ∧ x.2.1.val x.1 (fun _ => True) go!".touch" = none ∧
      cm.val jm (fun _ => True) go!".touch" = none⌝)

/-- A half as two quarters. -/
theorem osPathS_quarters (R : Roots) (d : GoString) (j : Ino) :
    osPathS (GF := GF) R d (DFrac.own (1 : Qp).half) j ⊣⊢
      osPathS R d (DFrac.own (1 : Qp).half.half) j ∗ osPathS R d (DFrac.own (1 : Qp).half.half) j := by
  have h := Fs.osPathS_frac (GF := GF) R d (1 : Qp).half.half (1 : Qp).half.half j
  rw [Qp.half_add_half] at h
  exact h

theorem osPathS_halves (R : Roots) (d : GoString) (j : Ino) :
    osPathS (GF := GF) R d (DFrac.own 1) j ⊣⊢
      osPathS R d (DFrac.own (1 : Qp).half) j ∗ osPathS R d (DFrac.own (1 : Qp).half) j := by
  have h := Fs.osPathS_frac (GF := GF) R d (1 : Qp).half (1 : Qp).half j
  rw [Qp.half_add_half] at h
  exact h

theorem osPathS_qq (R : Roots) (d : GoString) (j : Ino) :
    osPathS (GF := GF) R d (DFrac.own ((1 : Qp).half.half + (1 : Qp).half.half)) j ⊣⊢
      osPathS R d (DFrac.own (1 : Qp).half) j := by
  rw [Qp.half_add_half]
  exact .rfl

theorem osNames_quarters (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (GF := GF) j N (DFrac.own (1 : Qp).half) h ⊣⊢
      osNames j N (DFrac.own (1 : Qp).half.half) h ∗ osNames j N (DFrac.own (1 : Qp).half.half) h := by
  have e := Fs.osNames_frac (GF := GF) j N (1 : Qp).half.half (1 : Qp).half.half h
  rw [Qp.half_add_half] at e
  exact e

/-- **Item 5: hTM** (`bootFirstG.touchM.law`) from `fileutil.TouchDirAll.spec`, the data side's start being the store
and code's side at `first` with the leftover probe file of `member` (`dataMTouch`, a premise: see its docstring), and a
frame `Fa` that gives the file system's invariants (at the first start, `compLeftAK`'s `walAreaOk`). The prep
(`dataPrepM`) splits `jd`'s claims at `member`; if the row has no member directory, `TouchDirAll` runs at `.absent`
under the store's `mkdir` lend (`dataMkLendM`), and code's claim is agreed with the body's after it (`dataAgreeM`);
else at `.dir jm` under the store's probe lend (`dataProbeLend`), with a spine to `member` out of a quarter of code's
claim and path. -/
theorem dataTouchM_holds (hT : fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (Fa : IProp GF) (hFa : Fa ⊢ Fa ∗ osInv ∗ osAboveInv) (hdd : c.dd = cfg.DataDir') :
    bootFirstG.touchM.law cfg
      iprop(Fa ∗ isDataStore c cl g γt ∗ ∃ x : Ino × DirCl × DataSub × backend.Data, dataCodeFx c g d x ∗
        WalFs.tmpEnt (dataMTouch x) ∗ ⌜x.2.1.val x.1 (fun _ => True) go!".touch" = none⌝)
      Fa (dataFsnM c cl g γt d) := by
  intro lg
  iintro %Φ ⟨#Hpkg, #Hlg, HFa, #Hs, %x, Hc, Htmp, %htd⟩ HΦ
  ihave HFa := hFa $$ HFa
  icases HFa with ⟨HFa, #Hos, #Hab⟩
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  obtain ⟨jx, cd, ms, Dd⟩ := x
  iunfold dataCodeFx at Hc
  icases Hc with ⟨Ha, %jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hx, Hdr, Hrc⟩
  obtain ⟨hjs, hjd, hsm⟩ := hx
  dsimp only at hjd hsm htd
  subst jx
  iunfold dataRowC at Hrc
  icases Hrc with ⟨Hcd, Hms⟩
  dsimp only
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod dataPrepM c cl g γt Jv iv jd cd ms Dd hsm $$ Hs Hnc Hvw Hdr Hcd with ⟨Hnc, Hvw, %hm, %h2, Hdr, Hm, He, %hpre⟩
  obtain ⟨hR, hcl, hlen, hnone, hdir, htv⟩ := hpre
  have hne : (go!".touch" : GoString) ≠ go!"member" := by decide
  have htv2 : ∀ h1 : NamesH, (DirCl.split go!"member" h1 h2).val jd (fun _ => True) go!".touch" = none := by
    intro h1
    have e := htv
    simp only [DirCl.val, if_neg hne] at e ⊢
    rw [e]; exact htd
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  icases osPathS_cleanAbsT c.R c.dd _ jd $$ Hp with ⟨Hp, %hclA⟩
  rw [← hdd, WalFs.join_child hclA nameOk_memberT]
  have hlen' : (child c.dd go!"member").length < 2 ^ 60 := by
    have h6 : (go!"member" : GoString).length = 6 := by decide
    simp only [child, List.length_append, List.length_cons, h6]
    omega
  rcases ms with _ | ⟨jm, cm, ss⟩
  · -- no member directory: `TouchDirAll`'s `.absent` arm under the store's `mkdir` lend
    dsimp only
    have hnone' := hnone rfl
    ihave #HL := dataMkLendM c cl g γt jd h2 Dd Jv iv $$ Hs
    imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
    have hT1 := hT lg c.R (child c.dd go!"member") (.absent jd c.dd go!"member" 0) (DFrac.own 1) 1
      (.only [go!"member"]) (1 : Qp).half (1 : Qp).half hm (dataLdM g jd h2 Dd Jv iv) (dataLdJM g jd h2 Dd Jv iv)
      hlen' (Qp.half_add_half 1) ⟨rfl, nameOk_memberT, rfl, hnone', 1, rfl⟩
    simp only [TouchAt.ino, TouchAt.base] at hT1
    iapply wp_ncfupd_post _ _ rfl
    wp_apply hT1 $$ [Hp Hcp Hm Hdr Hvw] as %terr ⟨-, Hp, Hcp, %h', Hm, -, Hr⟩
    · iframe Hp Hcp Hm
      iframe #
      iunfold dataLdM
      ileft
      iframe Hdr Hvw
    icases Hr with (⟨%Hne, Hfe, -⟩ | ⟨%Heq, %hJ, %J, %n, %hJp, HJ, HLdJ, -⟩)
    · iintro Hnc
      imodintro
      iframe Hnc
      iapply HΦ
      ileft
      iframe Hfe
      ipureintro; exact Hne
    subst Heq
    iintro Hnc
    imod Fs.osNames_histCoh c.R J (.except []) _ hJ CoPset.subseteq_top $$ Hsi HJ with ⟨HJ, %hcJ⟩
    have htJ : (DirCl.whole hJ).val J (fun _ => True) go!".touch" = none := by
      simp only [DirCl.val]
      rw [hcJ.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (by simp [NameSet.Mem]), hJp.2.2.2.2.1]
      simp
    unfold dataLdJM dataLdP
    icases HLdJ with ⟨%cd', Hdr, Hvw, %hP⟩
    obtain ⟨hm', hcd', -⟩ := hP
    subst hcd'
    simp only [DirCl.setTouch]
    imod dataAgreeM c cl g γt Jv iv jd (DirCl.split go!"member" hm' h2) (some (J, DirCl.whole hJ, none)) Dd h' rfl
      $$ Hs Hnc Hvw Hdr Hm with ⟨Hnc, Hvw, Hdr, Hm, %hag⟩
    have hmh : hm' = h' := hag hm' h2 rfl
    rw [hmh]
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iframe HFa
    iunfold dataFsnM
    iframe Hs
    iexists ((jd, DirCl.split go!"member" h' h2, (some (J, DirCl.whole hJ, none) : DataSub), Dd) :
      Ino × DirCl × DataSub × backend.Data)
    isplitl
    · iunfold dataCodeFx
      iframe Ha
      iexists jd, Jv, iv
      iframe Hvw Hp Hcp Hk Hdr
      isplitr
      · ipureintro
        refine ⟨fun jm0 cm0 js hs hx => ?_, rfl, rfl⟩
        simp at hx
      iunfold dataRowC
      dsimp only
      isplitl [Hm He]
      · iapply (DirCl.own_splitT jd _ go!"member" h' h2).2
        iframe Hm He
      · iapply (DirCl.own_whole J _ hJ).2
        iexact HJ
    · ipureintro; exact ⟨J, DirCl.whole hJ, rfl, htv2 h', htJ⟩
  · -- a member directory a crash left: `TouchDirAll`'s `.dir` arm under the store's probe lend
    dsimp only
    have hss : ss = none := by
      cases ss with
      | none => rfl
      | some p => exact absurd hsm (by simp [DataSub.snapMade])
    subst hss
    have hmj := hdir jm cm none rfl
    -- the probe's claim and its current `.touch` (the claim's coherence)
    icases (DirCl.own_touch jm _ cm).1 $$ Hms with ⟨Hmt, Hrest⟩
    imod Fs.osNames_histCoh c.R jm cm.touchN _ cm.touchH CoPset.subseteq_top $$ Hsi Hmt with ⟨Hmt, %hcoh⟩
    have hmt : dataMTouch ((jd, cd, (some (jm, cm, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) =
        cm.touchH.cur !! go!".touch" := by
      simp only [dataMTouch]
      rw [DirCl.val_touch]
      exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cm)
    rw [hmt]
    -- a spine to `member` out of a quarter of code's path and claim
    icases (osPathS_halves c.R c.dd jd).1 $$ Hp with ⟨Hp1, Hp2⟩
    icases (osPathS_quarters c.R c.dd jd).1 $$ Hp1 with ⟨Hpa, Hpb⟩
    icases (osNames_quarters jd (.only [go!"member"]) hm).1 $$ Hm with ⟨Hma, Hmb⟩
    icases Fs.osCallPerm_child c.R c.dd go!"member" _ jd 1 $$ Hpb Hcp with ⟨Hpb, Hcp⟩
    ihave HpJ := Fs.osPathS_child c.R c.dd go!"member" (DFrac.own (1 : Qp).half.half) jd jm hm nameOk_memberT hmj
      $$ Hpa Hma
    ihave #HL := dataProbeLend c cl g γt jd Dd jm cm none (fun cd' => cd' = DirCl.split go!"member" hm h2) Jv iv
      cm.touchN rfl (fun _ _ _ _ _ => rfl) $$ Hs
    -- (#92 item 7) the `.dir` arm's log bound: the trivial one (its commit bound is not used here)
    imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
    have hT1 := hT lg c.R (child c.dd go!"member") (.dir jm 0) (DFrac.own (1 : Qp).half.half) 1 cm.touchN
      (1 : Qp).half (1 : Qp).half cm.touchH
      (dataLdP g jd Dd jm cm none (fun cd' => cd' = DirCl.split go!"member" hm h2) Jv iv)
      (fun _ _ => iprop(True)) hlen' (Qp.half_add_half 1) (DirCl.touchN_mem cm)
    simp only [TouchAt.ino, TouchAt.base] at hT1
    iapply wp_fupd
    wp_apply hT1 $$ [HpJ Hcp Hmt Hdr Hvw Htmp] as %terr ⟨#Hfe, HpJ, Hcp, %h', Hmt, HLd, -, %hpost, -⟩
    · iframe HpJ Hcp Hmt Htmp
      iframe #
      iunfold dataLdP
      iexists (DirCl.split go!"member" hm h2)
      rw [DirCl.setTouch_touchH]
      iframe Hdr Hvw
      ipureintro; rfl
    cases terr with
    | ok e =>
      imodintro
      iapply HΦ
      ileft
      isplitr
      · ipureintro; intro hc; cases hc
      iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
    | nil =>
      -- the spine to `member` taken apart: code's path and claim whole again
      icases Fs.osCallPerm_unchild c.R c.dd go!"member" _ jd 1 $$ Hpb Hcp with ⟨Hpb, Hcp⟩
      ihave Hu := Fs.osPathS_unchild c.R c.dd go!"member" jd jm ((1 : Qp).half.half) ((1 : Qp).half.half)
        nameOk_memberT $$ [HpJ Hpb]
      · iframe HpJ Hpb
      icases Hu with ⟨%h'', Hpab, Hma, %-⟩
      icases Fs.osNames_agree jd (.only [go!"member"]) _ _ h'' hm $$ Hma Hmb with %he
      rw [he]
      ihave Hm := (osNames_quarters jd (.only [go!"member"]) hm).2 $$ [Hma Hmb]
      · iframe Hma Hmb
      ihave Hpab := (osPathS_qq c.R c.dd jd).1 $$ Hpab
      ihave Hp := (osPathS_halves c.R c.dd jd).2 $$ [Hpab Hp2]
      · iframe Hpab Hp2
      iunfold dataLdP at HLd
      icases HLd with ⟨%cd', Hdr, Hvw, %hP⟩
      subst hP
      imod Fs.osNames_histCoh c.R jm cm.touchN _ h' CoPset.subseteq_top $$ Hsi Hmt with ⟨Hmt, %hc'⟩
      have htm1 : (cm.setTouch h').val jm (fun _ => True) go!".touch" = none := by
        rw [DirCl.setTouch_val_touch,
          hc'.2 (fun _ => True) (fun _ _ => trivial) go!".touch" (DirCl.touchN_mem cm)]
        exact hpost.1 rfl
      ihave Hcm := (DirCl.own_setTouch jm _ cm h').2 $$ [Hmt Hrest]
      · iframe Hmt Hrest
      imodintro
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iframe HFa
      iunfold dataFsnM
      iframe Hs
      iexists ((jd, DirCl.split go!"member" hm h2, (some (jm, cm.setTouch h', none) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data)
      isplitl
      · iunfold dataCodeFx
        iframe Ha
        iexists jd, Jv, iv
        iframe Hvw Hp Hcp Hk Hdr
        isplitr
        · ipureintro
          exact ⟨dataJsTouchOnly_cm hjs, rfl, hsm⟩
        iunfold dataRowC
        dsimp only
        isplitl [Hm He]
        · iapply (DirCl.own_splitT jd _ go!"member" hm h2).2
          iframe Hm He
        · iexact Hcm
      · ipureintro; exact ⟨jm, cm.setTouch h', rfl, htv2 hm, htm1⟩

end iris

end Robust
end EtcdGrove
end Perennial

end
