/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2 scaffolding, not for landing).** snap-lend hTM (H7-data2, 2026-12-09; ledger "snap-lend
(hTM, hSS)", "`osNamesLendMk`'s mkdir step takes `⌜h.cur !! b = none⌝`", "`mkNew` … also gives the new directory's crash
value"): the data store's lend of `TouchDirAll(member)` at the first start (`bootFirstG.touchM.law`), over
`fileutil.TouchDirAll.spec`. Plan: `logs/h7/data2/htm-sketch.md` §1.

This first part: the pure facts of the lent `mkdir` of `member` (`dataLeftHA`, `dataMsTie`, `dataGoneTie` at the new
row `(jd, split member h' h2, some (J, whole hJ, none))`), from the new directory's crash value (`mkNew`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Spec.os.Mkdir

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
  rw [if_neg (by simp [hx])]
  simp

/-- After a kept entry writing `b`, last in a claim's history, `b` holds what that entry left. -/
theorem valAfter_log_of (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_pos (by simp [hK, hw])]
  simp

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
    simp [GMap.lookup_insert]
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

end pure

end Robust
end EtcdGrove
end Perennial

end
