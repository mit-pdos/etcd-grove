/-
**The two member round-trip axioms' statements, proved** (member-rt, 2026-12-04, `notes/recover-proof.md`,
"member-rt"): `apply.memberEnc_id_learner_holds` and `membership.membersOf_decode_holds` state exactly
`apply.memberEnc_id_learner` (`RestModel.lean`) and `membership.membersOf_decode` (`InvRest.lean`), and
prove them from the round trip `membership.memDecodeT_encB` (`api/membership/JsonMemberRT.lean`): the
decoder `memDecodeT` reads `memberEnc mm = memberEncB mm.peerNil mm` back as `encSt`, whose id and
learner flag are `mm`'s, whatever its strings, and whose peer URLs are `mm`'s when they are valid UTF-8.
Pure.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberRT

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open JsonScan models_lab.jsoncodec

/-- **`apply.memberEnc_id_learner`'s statement, proved**: equal encodings, equal ids and learner
flags (`membership.memberEncB_id_learner`). -/
theorem apply.memberEnc_id_learner_holds [GooseExts] (a b : apply.MemberM)
    (h : apply.memberEnc a = apply.memberEnc b) :
    a.id = b.id ∧ a.isLearner = b.isLearner :=
  membership.memberEncB_id_learner a.peerNil b.peerNil a b h

/-- The `members` bucket of `hm` holds `memberEnc mm` at an id `id` that is `mm`'s, `ms`'s first
member of that id; nothing at an id no member of `ms` has. -/
theorem membership.membersOf_lookup [GooseExts] (bm : Option backend.BktData)
    (ms : List apply.MemberM)
    (hm : ∀ k v, (bm.getD ∅).lookup k = some v ↔
      ∃ mm ∈ ms, k = apply.memberKey mm.id ∧ v = apply.memberEnc mm) (id : w64) :
    (bm.getD ∅).lookup (apply.memberKey id) =
      (ms.find? (·.id = id)).map apply.memberEnc := by
  cases hf : ms.find? (·.id = id) with
  | some mm =>
    have hmem := List.mem_of_find?_eq_some hf
    have hid : mm.id = id := by simpa using List.find?_some hf
    exact (hm _ _).mpr ⟨mm, hmem, by rw [hid], rfl⟩
  | none =>
    cases hl : (bm.getD ∅).lookup (apply.memberKey id) with
    | none => rfl
    | some v =>
      obtain ⟨mm, hmem, hk, -⟩ := (hm _ _).mp hl
      have hid := apply.memberKey_inj _ _ hk
      have := List.find?_eq_none.mp hf mm hmem
      simp [hid] at this

/-- **`membership.membersOf_decode`'s statement, proved**: each member's stored `memberEnc mm`
decodes (`memDecodeT_encB`) to its learner flag, and to its peer URLs when they are valid UTF-8
(`quoteDec_utf8_0`). -/
theorem membership.membersOf_decode_holds [GooseExts] (bm br : Option backend.BktData)
    (ms : List apply.MemberM) (rs : List w64)
    (hm : ∀ k v, (bm.getD ∅).lookup k = some v ↔
      ∃ mm ∈ ms, k = apply.memberKey mm.id ∧ v = apply.memberEnc mm)
    (hnd : (ms.map (·.id)).Nodup)
    (hr : ∀ k, ((br.getD ∅).lookup k).isSome = true ↔ ∃ id ∈ rs, k = apply.memberKey id) :
    (∀ id, ((membership.membersOf bm br).1 !! id).map (·.2) =
      (ms.find? (·.id = id)).map (·.isLearner)) ∧
    ((∀ mm ∈ ms, ∀ u ∈ mm.peerURLs, utf8Valid u) → ∀ id, (membership.membersOf bm br).1 !! id =
      (ms.find? (·.id = id)).map (fun mm => (mm.peerURLs, mm.isLearner))) := by
  have hat : ∀ id, (membership.membersOf bm br).1 !! id =
      (ms.find? (·.id = id)).map (fun mm =>
        ((membership.encSt mm.peerNil mm).m.peerURLs, (membership.encSt mm.peerNil mm).m.isLearner)) := by
    intro id
    show ((bm.getD ∅).lookup (apply.memberKey id)).bind (fun v =>
      (membership.memDecodeT ⟨id, [], false, [], [], true⟩ v).map fun st =>
        (st.m.peerURLs, st.m.isLearner)) = _
    rw [membership.membersOf_lookup bm ms hm id]
    cases ms.find? (·.id = id) with
    | none => rfl
    | some mm =>
      show (membership.memDecodeT ⟨id, [], false, [], [], true⟩
        (membership.memberEncB mm.peerNil mm)).map _ = _
      rw [membership.memDecodeT_encB]
      rfl
  refine ⟨fun id => ?_, fun hu id => ?_⟩
  · rw [hat, Option.map_map]
    rfl
  · rw [hat]
    cases hf : ms.find? (·.id = id) with
    | none => rfl
    | some mm =>
      have hmem := List.mem_of_find?_eq_some hf
      have hmap : mm.peerURLs.map (quoteDec · 0) = mm.peerURLs := by
        conv => rhs; rw [← List.map_id mm.peerURLs]
        exact List.map_congr_left (fun u h => quoteDec_utf8_0 u (hu mm hmem u h))
      show some (mm.peerURLs.map (quoteDec · 0), mm.isLearner) = _
      rw [hmap]; rfl

end EtcdGrove
end Perennial
