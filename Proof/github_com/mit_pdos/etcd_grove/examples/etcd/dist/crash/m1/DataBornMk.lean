/- Lean-first (no Rocq counterpart).

**The member directory's `mkdir` window: the per-crash facts** (Data/K1 lead 26; I-F; ledger "the mkdir window",
addendum 4). `TouchDirAll(cfg.MemberDir())` (`bootstrap.go:68`) makes the missing member directory with `os.Mkdir`
(`fileutil.go:36-45`), probes it, then syncs the parent. `os.Mkdir.specS`'s `mkNew` knows the new directory's claim only
at the crashes that keep the `mkdir` (`K x`); a crash dropping it may find an earlier life of the inode there. So a level's
crash facts are stated per crash (`lvlFactK`) and held by the link above it, guarded by the link's crash value: after
the `mkdir` the guard gives `K x` (`linkPend_mk`), and `K x` gives the new level's facts (`lvlFactK_new`); probe steps
keep them at each crash (`lvlFactK_step`).

Defs tier: pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTouch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Fs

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
    (hp : linkPend j b none h) (hc : c !! b = some (.dir o.1)) :
    linkPend j b (some o) (h.log x (mkEnt j b o.1 s) c) ∧
      ∀ K : Nat → Prop, (h.log x (mkEnt j b o.1 s) c).valAfter j K b = some (.dir o.1) → K x := by
  classical
  have h0 : ∀ K : Nat → Prop, h.valAfter j K b = none := fun K => by
    rcases hp.2 K with e | e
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
  refine ⟨⟨by simp [NamesH.log, hc], fun K => ?_⟩, fun K hK => ?_⟩
  · by_cases hK : K x
    · exact .inr (by rw [hlast K hK]; rfl)
    · exact .inl (by rw [hskip K hK, h0 K])
  · refine Classical.byContradiction fun hn => ?_
    rw [hskip K hn, h0 K] at hK
    cases hK

end pure

end Skel
end etcd_dist
end EtcdGrove
end Perennial
