/-
**The peers' network of a first start** (hNS H7, N5, 2026-12-08; the ledger's entry "hNS H7 N5", coordinator-E #84
7505824086 item 4): `bootNetOk H cfg U`, what `bootstrap`'s first start gives `isMemberBootstrapped`
(`bootstrap.go:388`, `cluster_util.go:41-55`), which sends `GET <peer>/members` to every other member's peer URL through
the round tripper. In the precondition of `bootstrapNewClusterNoWAL.spec`, `bootstrapCluster.spec` (its first-start arm)
and `bootstrap.spec`. Indexed by member id as `etcd_dist.bootRTOk` is. A defs module. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RemoteCluster
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (hNS H7, N5) **The peers' network a first start's `isMemberBootstrapped` asks** (`bootstrap.go:388`,
`cluster_util.go:41-55`: a `GET <peer>/members` to every other member's peer URL through the round tripper): for every
other member `pid` of the initial cluster (`bootGo.ps`, not this member's `bootGo.id`) and each of its peer URLs
`http://a` (`bootGo.dir`), `a` a host `url.Parse` keeps (`http.urlHostOk`), its protocol under `H` answering
`GET /members` as the decoder needs (`http.Proto.membersOk`), and registered (`http.httpProtoAt`). Indexed as
`etcd_dist.bootRTOk`, which gives the registration at `H := raftHttpNet (netRh γn)` (`raftHttpNet_membersOk`).
Vacuous for a one-member cluster (`bootNetOk_lone`). -/
def bootNetOk (H : http.HttpNet GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) :
    IProp GF :=
  iprop(⌜∀ (pid : w64) (a : GoString), pid ∈ bootGo.ps U cfg.InitialClusterToken' → pid ≠ bootGo.id cfg U →
        go!"http://" ++ a ∈ bootGo.dir U cfg.InitialClusterToken' pid →
        http.urlHostOk a ∧ (H.proto a).membersOk⌝ ∗
    □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ bootGo.ps U cfg.InitialClusterToken' ∧ pid ≠ bootGo.id cfg U ∧
        go!"http://" ++ a ∈ bootGo.dir U cfg.InitialClusterToken' pid⌝ -∗
      http.httpProtoAt a (H.proto a))

instance bootNetOk_persistent (H : http.HttpNet GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) : Persistent (bootNetOk H cfg U) := by
  unfold bootNetOk; infer_instance

/-- A peer of the initial cluster is the id of one of its entries. -/
theorem bootGo.mem_ps (U : BootURLs) (token : GoString) (pid : w64) (h : pid ∈ bootGo.ps U token) :
    ∃ k, (U.initMap !! k).isSome ∧ pid = (bootGo.memberOf U token k).id := by
  unfold bootGo.ps bootGo.members at h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((List.mergeSort_perm _ _).mem_iff.1 hm)
  exact ⟨k, (GMap.mem_dom_list _ _).1 hk, rfl⟩

/-- A network whose protocols promise nothing (moved from `bootstrap.lean`'s `bootstrap.anyNet`, hNS H7, N5): where no
request is sent, as for a one-member cluster (`bootNetOk_lone'`). -/
def bootNetAny : http.HttpNet GF where
  proto _ :=
    { req := (fun _ _ => (iprop(True) : IProp GF))
      req_pers := (fun _ _ => inferInstance)
      resp := (fun _ _ _ _ => (iprop(True) : IProp GF))
      resp_pers := (fun _ _ _ _ => inferInstance)
      rhdr := (fun _ _ => True)
      streamed := (fun _ => False)
      sreq := (fun _ _ _ _ => (iprop(True) : IProp GF))
      sreq_pers := (fun _ _ _ _ => inferInstance) }

/-- **`bootNetOk` of a one-member cluster** (the configuration's own entry the only one): there is no other peer, at
any network. -/
theorem bootNetOk_lone (H : http.HttpNet GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (h : ∀ k, (U.initMap !! k).isSome → k = cfg.Name') :
    ⊢ bootNetOk H cfg U := by
  have hps : ∀ pid, pid ∈ bootGo.ps U cfg.InitialClusterToken' → pid = bootGo.id cfg U := by
    intro pid hp
    obtain ⟨k, hk, rfl⟩ := bootGo.mem_ps U _ pid hp
    rw [h k hk]; rfl
  unfold bootNetOk
  iintro
  isplitr
  · ipureintro
    intro pid a hp hne _
    exact absurd (hps pid hp) hne
  · imodintro
    iintro %pid %a %hp
    obtain ⟨hp, hne, -⟩ := hp
    exact absurd (hps pid hp) hne

/-- `bootNetOk_lone` at some network (`bootNetAny`), the form of `bootstrap.spec`'s precondition. -/
theorem bootNetOk_lone' (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (h : ∀ k, (U.initMap !! k).isSome → k = cfg.Name') :
    ⊢ ∃ H : http.HttpNet GF, bootNetOk H cfg U := by
  iexists bootNetAny
  iapply (bootNetOk_lone bootNetAny cfg U h)

end defs

end EtcdGrove
end Perennial
