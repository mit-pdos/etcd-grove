/-
What bcrypt's specs give of a stored hash: its own password is accepted, and another one is refused when the
two do not collide (`bcrypt.NoCollision`, a hypothesis here). The axiom that the `authAdmin` workload's two
passwords do not collide, `bcrypt.noCollision_aaPw`, is kept off `lean` until a proof uses it (coordinator-E, #101
7932979271; branch `p2-bcrypt-nocollision/2026-12-21`). (#101: zeldovich, and
coordinator-E 7931752491 for the form; `notes/axiom-review/bcrypt-nocollision.md`, 2026-12-21.) Lean-first.
-/
module

public import Spec.golang_org.x.crypto.bcrypt.Model
public import Proof.golang_org.x.crypto.bcrypt.ModelHash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- `authAdmin`'s two passwords do not collide at the model's hash function: the witness of
`bcrypt.noCollision_aaPw`. -/
theorem bcrypt.noCollision_aaPw_witness : bcrypt.noCollisionBy bcrypt.modelHash go!"w-pw1" go!"w-pw2" := by
  intro cost salt _
  unfold bcrypt.modelHash
  rw [bcrypt.keyOf_fifth, bcrypt.keyOf_fifth]
  decide

/-- **The old password is refused**: `CompareHashAndPassword` of a hash of `q` and the password `p`, which do not
collide, is not `nil`. -/
theorem bcrypt.refused_of_noCollision {h p q : List w8} {ok : Prop} (hn : bcrypt.NoCollision p q)
    (hh : bcrypt.isHashOf h q) (hv : bcrypt.verdictBy bcrypt.rawHash h p ok) : ¬ ok := by
  obtain ⟨cost, salt, hp, rfl⟩ := hh
  exact fun hok => hn cost salt hp ((hv cost salt _ hp rfl).mp hok)

/-- The password a hash was made of is accepted. -/
theorem bcrypt.accepted_self {h p : List w8} {ok : Prop} (hh : bcrypt.isHashOf h p)
    (hv : bcrypt.verdictBy bcrypt.rawHash h p ok) : ok := by
  obtain ⟨cost, salt, hp, rfl⟩ := hh
  exact (hv cost salt _ hp rfl).mpr rfl

end EtcdGrove
end Perennial
