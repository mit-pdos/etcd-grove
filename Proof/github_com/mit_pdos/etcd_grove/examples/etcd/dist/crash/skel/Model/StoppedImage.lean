/- I-S. Separate recovery of a stopped image from use of its WAL
commit. Preserve the actual provenance in the physical store. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Slices

@[expose] public section
set_option autoImplicit false
namespace Perennial.EtcdGrove.Skel.Model
variable {P : Params}

/-- I-S. A crash clears the pending rename. The file, snapshot and WAL
invariants hold independently of a receipt for the installed image.
Project out just the proof-only provenance at the recovery boundary. -/
theorem stopped_image_of_slices_crash {C : List P.Ent} {w w' : WalAbsG P.Md (RS P)}
    {d d' : DataAbs P} {A : List Nat}
    (hM : MOk C d A) (hW : WOk C w A) (hF : IF P C w d)
    (hnone : w = .none → d.ren = none) (hw : walAbsCrashG w w') (hd : dataAbsCrash P d d') :
    NodeInv P ⟨C, w', {d' with prov := none}, none⟩ ∧ d'.ren = none := by
  have hr : d'.ren = none := by
    rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  have hf := IF_crash hw hd hF hM.1.1 hM.1.2 hnone
  refine ⟨NodeInv_of_slices (A := A) ?_ (WOk_crash hW hw) ?_ ?_ ?_, hr⟩
  · have hm := MOk_crash hM hd
    exact hm
  · cases w' <;> exact hf
  · simp [hr]
  · simp [WDOk, hr]

/-- I-S. Provenance has no effect on the snapshot choice or replay. -/
theorem recover_without_provenance (w : WalAbsG P.Md (RS P)) (d : DataAbs P) :
    recover P w {d with prov := none} = recover P w d := by
  cases w <;> simp only [recover, recoverD]

/-- I-S. Recover all physical and replay conclusions on the actual
data. No claim of a successful Go WAL open is made. -/
theorem stopped_image_recover {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P}
    (h : NodeInv P ⟨C, w, {d with prov := none}, none⟩) :
    (allBlank P (hist w) → recover P w d = some .fresh) ∧
    ∀ σ, (hist w).getLast? = some σ → ¬ allBlank P (hist w) → ∃ D, recover P w d = some (.image σ D) ∧
      walOk P C σ ∧ Img P C D ∧ σ.snapIdx ≤ D.ci ∧
      P.kvEq (replayN P σ.ent D.kv D.ci (σ.commit - D.ci)) (img P (C.take (max D.ci σ.commit))) := by
  rw [← recover_without_provenance w d]
  exact recover_ok h

/-- I-S. On a returning path recover the original invariant at the
actual provenance, using the actual WAL bound. -/
theorem stopped_image_restore {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P}
    (h : NodeInv P ⟨C, w, {d with prov := none}, none⟩) (hwd : WDOk w d) :
    NodeInv P ⟨C, w, d, none⟩ := by
  refine ⟨h.wf, h.iW, h.iB, h.iBs, h.iS, ?_, h.born, h.renI, h.renBoot, ?_, hwd⟩
  · cases w <;> exact h.iF
  · intro r hr; cases hr

/-- I-S. A node at rest with its provenance is one without it (the
stopped image of a disk whose `WDOk` holds; the converse of
`stopped_image_restore`). -/
theorem stopped_image_of_nodeInv {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P}
    (h : NodeInv P ⟨C, w, d, none⟩) : NodeInv P ⟨C, w, {d with prov := none}, none⟩ := by
  refine ⟨h.wf, h.iW, h.iB, h.iBs, h.iS, ?_, h.born, h.renI, h.renBoot, ?_, ⟨h.wdok.1, ?_⟩⟩
  · cases w <;> exact h.iF
  · intro r hr; cases hr
  · intro j hj; cases hj

end Perennial.EtcdGrove.Skel.Model
