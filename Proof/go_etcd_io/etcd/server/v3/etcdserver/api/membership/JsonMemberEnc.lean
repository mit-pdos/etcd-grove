/-
**`json.Marshal` of a member, as a function of its value and its peer-URL slice's nil-ness**
(`membership.memberEncB`; B3 after the total spec, `notes/recover-proof.md`, "B3 (recover-b3,
2026-12-04)"): the definition proposed for `apply.memberEnc` under option (b) (coordinator-E, #50
7404355989: the member's record keeps whether `PeerURLs` is nil). `memberJson_eq_encB`: the model's
`json.Marshal` of a `Member` (`membership.memberJson`, proved of the generated encoder) is it.
Difference test against real `encoding/json`: `examples/axiomcx/memberencnil`, `TestMemberEncBDiff`.
Pure; not yet named by any spec or axiom.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Json
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.MemberModel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec Classical

section json
variable [GooseExts]

/-- **`json.Marshal` of a member `mm` whose peer-URL slice is nil iff `pn`** (a nil slice holds no
strings: `pn` matters only when `mm.peerURLs = []`): `id`; `peerURLs`, `null` for a nil slice, else
an array; `isLearner` when set; `name` when not empty; `clientURLs` when it holds some (`omitempty`:
nil and empty alike omitted). -/
def membership.memberEncB (pn : Bool) (mm : apply.MemberM) : List w8 :=
  [W8 123] ++ (go!"\"id\":" ++ decU64 mm.id ++ go!",\"peerURLs\":" ++
    membership.jsonStrSlice (pn && decide (mm.peerURLs = [])) mm.peerURLs ++
    (if mm.isLearner then go!",\"isLearner\":true" else []) ++
    (if mm.name = [] then [] else go!",\"name\":" ++ jsonQuote mm.name) ++
    (if mm.clientURLs = [] then [] else go!",\"clientURLs\":" ++
      membership.jsonStrSlice false mm.clientURLs)) ++ [W8 125]

/-- **The model's `json.Marshal` of a `Member` value `v` is `memberEncB`** of its record: the URL
slices holding `ps` and `cs` (a nil slice holds none), the peer-URL slice's nil-ness as `pn`. -/
theorem membership.memberJson_eq_encB
    (v : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member) (ps cs : List GoString)
    (hp : v.RaftAttributes'.PeerURLs' = slice.nil → ps = [])
    (hc : v.Attributes'.ClientURLs' = slice.nil → cs = []) :
    membership.memberJson v ps cs =
      membership.memberEncB (decide (v.RaftAttributes'.PeerURLs' = slice.nil))
        ⟨v.ID', ps, v.RaftAttributes'.IsLearner', v.Attributes'.Name', cs,
          decide (v.RaftAttributes'.PeerURLs' = slice.nil)⟩ := by
  have e1 : decide (v.RaftAttributes'.PeerURLs' = slice.nil) =
      (decide (v.RaftAttributes'.PeerURLs' = slice.nil) && decide (ps = [])) := by
    by_cases h : v.RaftAttributes'.PeerURLs' = slice.nil
    · simp [h, hp h]
    · simp [h]
  have e2 : cs ≠ [] → decide (v.Attributes'.ClientURLs' = slice.nil) = false := by
    intro hne; by_cases h : v.Attributes'.ClientURLs' = slice.nil
    · exact absurd (hc h) hne
    · simp [h]
  unfold membership.memberJson membership.memberFieldsJson membership.memberEncB
  rw [← e1]
  by_cases hcs : cs = []
  · simp [hcs]
  · simp only [hcs, ↓reduceIte, e2 hcs]

end json

end EtcdGrove
end Perennial
