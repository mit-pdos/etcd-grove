/- The client slice is paired with its endpoints throughout the workload.
Ready packages the persistent facts needed to use each member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCount

@[expose] public section

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

def maintMembers (Ready : Loc → GoString → IProp GF) (clis eps : GoSlice) : IProp GF :=
  iprop(∃ (cs : List Loc) (addrs : List GoString),
    clis ↦*□ cs ∗ eps ↦*□ addrs ∗ ⌜cs ≠ []⌝ ∗
    ([∗list] c;ep ∈ cs;addrs, Ready c ep))

instance maintMembers_persistent (Ready : Loc → GoString → IProp GF)
    [∀ c ep, Persistent (Ready c ep)] (clis eps : GoSlice) :
    Persistent (maintMembers Ready clis eps) := by
  unfold maintMembers; infer_instance

abbrev maintOpSpec (Ready : Loc → GoString → IProp GF) (op : GoString) : Prop :=
  ∀ (clis eps : GoSlice) (cnt : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ maintMembers Ready clis eps ∗ isMaintCount cnt }}
    (App (App (App (Val (@! op)) (Val #clis)) (Val #eps)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

abbrev alarmCheck.spec (Ready : Loc → GoString → IProp GF) : Prop :=
  ∀ (cl : Loc) (ep : GoString) (cnt : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ Ready cl ep ∗ isMaintCount cnt }}
    (App (App (Val (@! client.alarmCheck)) (Val #cl)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

end
end etcd_dist_client
end EtcdGrove
end Perennial
