/-
The other members' peer URLs that `isMemberBootstrapped` asks (#85 imb leg, 2026-12-04,
`notes/bootstrap-imb-leg.md` P1): `remotePeerURLsOf vs name`, the peer URLs of the members of `vs` not
named `name`, in `vs`'s order (`getRemotePeerURLs`, `cluster_util.go:131-140`, before its sort). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The peer URLs of the members of `vs` not named `name`**, in `vs`'s order (pure). -/
def remotePeerURLsOf (vs : List apply.MemberM) (name : GoString) : List GoString :=
  (vs.filter (fun m => decide (m.name ≠ name))).flatMap apply.MemberM.peerURLs

theorem remotePeerURLsOf_nil (name : GoString) : remotePeerURLsOf [] name = [] := rfl

theorem remotePeerURLsOf_snoc (vs : List apply.MemberM) (v : apply.MemberM) (name : GoString) :
    remotePeerURLsOf (vs ++ [v]) name =
      remotePeerURLsOf vs name ++ (if v.name = name then [] else v.peerURLs) := by
  unfold remotePeerURLsOf
  by_cases h : v.name = name <;> simp [List.filter_append, List.flatMap_append, h]

/-- `remotePeerURLsOf` of a permutation is a permutation. -/
theorem remotePeerURLsOf_perm (vs vs' : List apply.MemberM) (name : GoString) (h : vs.Perm vs') :
    (remotePeerURLsOf vs name).Perm (remotePeerURLsOf vs' name) := by
  unfold remotePeerURLsOf
  exact (h.filter _).flatMap_right _

end EtcdGrove
end Perennial

end
