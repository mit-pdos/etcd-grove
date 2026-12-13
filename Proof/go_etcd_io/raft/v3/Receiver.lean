/- I-S, I-R. The snapshot receipt required by this storage attachment. -/
module

public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.MonoNat
public import Proof.go_etcd_io.raft.v3.Defs

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- I-S. Bind a receiver's floor and receipt map to this particular Raft attachment.
The fresh salt leaves infinitely many allocation choices, including for plain clients. -/
def recvBound (r : Option (GName × GName)) (ga : GName) : Prop :=
  ∃ salt : Nat, ga = (Pos.Countable.encode (r, salt)).toNat

theorem recvBound_agree {r s : Option (GName × GName)} {ga : GName}
    (hr : recvBound r ga) (hs : recvBound s ga) : r = s := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, he⟩ := hs
  exact congrArg Prod.fst (Pos.encode_inj (Pos.Pos_toNat_inj he))

theorem recvBound_infinite (r : Option (GName × GName)) : PredInfinite (recvBound r) := by
  intro xs
  let f := fun salt : Nat => (Pos.Countable.encode (r, salt)).toNat
  have hn : ((List.range (xs.length + 1)).map f).Nodup := by
    apply List.nodup_range.map
    intro a b hab he
    exact hab (congrArg Prod.snd (Pos.encode_inj (Pos.Pos_toNat_inj he)))
  apply Classical.byContradiction
  intro h
  have hs : (List.range (xs.length + 1)).map f ⊆ xs := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    exact Classical.byContradiction fun hnot => h ⟨f k, ⟨k, rfl⟩, hnot⟩
  have := List.Nodup.length_le_of_subset hn hs
  simp only [List.length_map, List.length_range] at this
  omega

variable {GF : BundledGFunctors} [AllG GF]

/-- I-R. Allocate the ordinary applied floor with its chosen receipt policy. -/
theorem recvFloor_alloc (r : Option (GName × GName)) (i : Nat) :
    ⊢ |==> ∃ ga, ⌜recvBound r ga⌝ ∗ monoNatAuthOwn (GF := GF) ga 1 i ∗ monoNatLbOwn ga i :=
  mono_nat_own_alloc_strong (recvBound r) i (recvBound_infinite r)

/-- I-S. The transport's obligation for this receiver. Plain transports have none. -/
def recvAt (rx : Option (GName × GName)) (i : w64) : IProp GF :=
  match rx with
  | none => iprop(True)
  | some (γf, γrc) => iprop(ghostMapElem γrc i DFrac.discard () ∨ monoNatLbOwn γf (uint.nat i))

instance (rx : Option (GName × GName)) (i : w64) : Persistent (recvAt (GF := GF) rx i) := by
  cases rx <;> unfold recvAt <;> infer_instance

/-- I-S. The receiver has either accepted the index or advanced its floor past it.
The data layer already owns both authorities. -/
def recvEvidence (ga : GName) (i : w64) : IProp GF :=
  iprop(∀ (γf γrc : GName), ⌜recvBound (some (γf, γrc)) ga⌝ -∗
    ghostMapElem γrc i DFrac.discard () ∨ monoNatLbOwn γf (uint.nat i))

instance (ga : GName) (i : w64) : Persistent (recvEvidence (GF := GF) ga i) := by
  unfold recvEvidence; infer_instance

theorem recvEvidence_plain {ga : GName} (h : recvBound none ga) (i : w64) :
    ⊢ recvEvidence (GF := GF) ga i := by
  unfold recvEvidence
  iintro %γf %γrc %ha
  cases recvBound_agree h ha

theorem recvEvidence_intro {ga γf γrc : GName} (h : recvBound (some (γf, γrc)) ga) (i : w64) :
    iprop(ghostMapElem (GF := GF) γrc i DFrac.discard () ∨ monoNatLbOwn γf (uint.nat i)) ⊢
      recvEvidence ga i := by
  unfold recvEvidence
  iintro H %γf' %γrc' %ha
  cases recvBound_agree h ha
  iexact H

theorem recvEvidence_elim {ga γf γrc : GName} (h : recvBound (some (γf, γrc)) ga) (i : w64) :
    recvEvidence (GF := GF) ga i ⊢
      iprop(ghostMapElem γrc i DFrac.discard () ∨ monoNatLbOwn γf (uint.nat i)) := by
  unfold recvEvidence
  iintro H; iapply H $$ %γf %γrc %h

end Perennial.EtcdGrove
