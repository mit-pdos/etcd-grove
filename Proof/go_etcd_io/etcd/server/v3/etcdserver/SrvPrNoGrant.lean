/- Lean-first (no Rocq counterpart).

**The lessor's deletes keep the server's `Pr` while no lease is granted** (I-L; D67 lead 15, G1, codex-1's #92
7679660916). At a start with nothing before it (`pre = []`) in a cluster that grants no lease (`lg = false`), the
applied table of every committed prefix is empty (`restart_noGrant`), so `srvPr`'s view holds the `lease` bucket created
and empty (the image arm: `restModel_lease`; the boot window: absent, empty, or as its creator leaves it, also empty).
A delete from it (`rbDel`, which creates the bucket empty if absent) leaves it empty: `rbUpdAll (srvPr γr k0 γls)`, from
the server's persistent `kvInv` and `srvRaftLogInv`. A general revoke, which advances the prefix, takes the apply link's
update instead (`SrvLentWrite.srvPr_write`). Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem bktData_delete_empty (k : GoString) : ((∅ : backend.BktData).delete k) = ∅ := by
  apply GMap.ext
  intro j
  by_cases h : k = j
  · subst h; simp [GMap.lookup_delete, GMap.lookup_empty]
  · rw [GMap.lookup_delete_ne _ h]

theorem bootRestView_lease : bootRestView.lookup mvcc.leaseName = some ∅ := by
  simp [bootRestView, authBucketsAfter, restBootBk, mvcc.leaseName,
    go_etcd_io.etcd.server.v3.storage.schema.leaseName]

/-- (I-L) **A view whose `lease` bucket is created and empty, or absent, keeps `restImg` under a lease delete**, when
it is absent only in the boot window. -/
theorem restImg_rbDel_empty {γr : ReadNames} {k0 : Nat} {A : List EntryModel}
    {v : GMap GoString backend.BktData} (k : GoString)
    (hl : v.lookup mvcc.leaseName = some ∅) (hv : restImg γr k0 A v) :
    restImg γr k0 A (mvcc.rbDel v mvcc.leaseName k) := by
  refine restImg_congr (fun n _ => ?_) hv
  unfold mvcc.rbDel
  rw [hl]
  simp only [Option.getD_some, bktData_delete_empty]
  by_cases h : mvcc.leaseName = n
  · subst h; rw [GMap.lookup_insert, hl]
  · rw [GMap.lookup_insert_ne _ _ h]

/-- (I-L) **With an empty applied table, a lease delete keeps `restImg`.** -/
theorem restImg_rbDel_noGrant {γr : ReadNames} {k0 : Nat} {A : List EntryModel}
    {v : GMap GoString backend.BktData} (k : GoString)
    (hids : (appliedTableM γr A).ids = []) (hv : restImg γr k0 A v) :
    restImg γr k0 A (mvcc.rbDel v mvcc.leaseName k) := by
  rcases hv with ⟨⟨f, hf, hD⟩, ha⟩ | ⟨hA, hpre, hc0, hb⟩
  · have hl : v.lookup mvcc.leaseName = some ∅ := by
      have := hD mvcc.leaseName (by unfold restBuckets mvcc.restBuckets; exact List.mem_cons_self ..)
        (by unfold auth.authBkts; decide)
      rw [this]
      have hT : (kvLeases γr.kv (γr.raft.pre ++ A)).ids = [] := by
        rw [← appliedTableM_true]; exact hids
      rw [hT, apply.restLeasesWith_nil, restModelAt_eq_take]
      exact restModel_lease _ _ _
    exact restImg_rbDel_empty k hl (Or.inl ⟨⟨f, hf, hD⟩, ha⟩)
  · right
    refine ⟨hA, hpre, hc0, ?_⟩
    have hx : bootBkOk mvcc.leaseName (some (((v.lookup mvcc.leaseName).getD ∅).delete k)) := by
      rcases hb mvcc.leaseName (by unfold restBuckets mvcc.restBuckets; exact List.mem_cons_self ..) with h | h | h
      · rw [h]; simp only [Option.getD_none, bktData_delete_empty]; exact bootBkOk_created _
      · rw [h]; simp only [Option.getD_some, bktData_delete_empty]; exact bootBkOk_created _
      · rw [h, bootRestView_lease]; simp only [Option.getD_some, bktData_delete_empty]
        exact bootBkOk_created _
    exact bootWinOk_insert hb hx

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-L) **At a cluster with nothing before its start that grants no lease, the lessor's every delete keeps
`srvPr`** (`mvcc.rbUpdAll`, what the store's open takes at an installed `Pr`), from the server's KV and raft-log
invariants. -/
theorem srvPr_rbUpdAll_noGrant (γr : ReadNames) (k0 : Nat) (γls : GName)
    (hpre : γr.raft.pre = []) (hlg : γr.kv.lg = false) :
    kvInv (GF := GF) γr.raft γr.kv ∗ srvRaftLogInv γr.raft ⊢ mvcc.rbUpdAll (srvPr γr k0 γls) := by
  iintro ⟨#Hkv, #Hr⟩
  iunfold mvcc.rbUpdAll
  iintro !> %r %k
  iunfold mvcc.rbUpd
  iintro %v0 %_ Hp
  iunfold srvPr at Hp
  icases Hp with ⟨%A, #HA, Hn, %hv⟩
  imod (restart_noGrant γr A hpre) $$ Hkv Hr HA with %Hids
  imodintro
  iunfold srvPr
  iexists A
  iframe HA Hn
  ipureintro
  exact restImg_rbDel_noGrant k (Hids hlg) hv

end defs

end EtcdGrove
end Perennial
