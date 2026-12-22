/-
**The no-collision axiom of `etcd/dist`'s `authAdmin` workload**: bcrypt's hashes of the two passwords it
gives the user `w` never collide, and what follows from it with bcrypt's specs. (#101: zeldovich, and
coordinator-E 7931752491 for the form; `notes/axiom-review/bcrypt-nocollision.md`, 2026-12-21.) Lean-first.
-/
module

public import Spec.golang_org.x.crypto.bcrypt.Model
public import Proof.golang_org.x.crypto.bcrypt.ModelHash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **Trust boundary (a cryptographic assumption)**: no cost and 16-byte salt give the passwords `"w-pw1"` and
`"w-pw2"` (`examples/etcd/dist/client/authadmin.go`'s `aaPw1`, `aaPw2`) one bcrypt hash.

**Why assume it.** It is a statement of two fixed passwords with different keys, not "different passwords never
match", which is false. Nobody can check it, but it is very probably true: for a random function with 184-bit
values, some salt (2^128 of them) and cost (28) breaks it with probability about 2^-51.
**Consistent**: `bcrypt.noCollision_aaPw_witness`, at the hash function of the witnesses of bcrypt's two other
axioms. **Never state it of two passwords with one key**: `bcrypt.not_noCollisionBy_of_keyOf_eq`. -/
axiom bcrypt.noCollision_aaPw : bcrypt.NoCollision go!"w-pw1" go!"w-pw2"

/-- `bcrypt.noCollision_aaPw` at the model's hash function. -/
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
