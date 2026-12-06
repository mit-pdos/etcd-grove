/- Lean-first (no Rocq counterpart). The proof of `cacheGen` (`Spec/.../dist/client/cacheGen.lean`): the closure
reads `w` (read-only once the closure is built); a writer's input is a Put of `etcdstart.Gen(txnwork.Keys())`'s
key and value (`GenKv wks`, so `GenIn`: `genIn_key`), a reader's a get of `cacheKey`'s key. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Keys
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Gen
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenLemmas
public import Perennial.Proof.github_com.goose_lang.primitive.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net EtcdGrove.etcd_txnlin etcdstart
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
theorem cacheGen.wp_proof (wp_Keys : Keys.spec (GF := GF) (hG := hG))
    (wp_Gen : etcdstart.Gen.spec (GF := GF) (hG := hG))
    (wp_cacheKey : cacheKey.spec (GF := GF) (hG := hG)) :
    cacheGen.spec (GF := GF) (hG := hG) := by
  intro w hw
  wp_start as #Hpk
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  wp_alloc_auto
  wp_pures
  wp_alloc_auto
  ipersist w
  wp_auto
  iapply HΦ
  iunfold perclient.genSpecId
  iintro %id
  imodintro
  iintro %Φ' %Hid HΦ'
  wp_auto
  wp_if_destruct
  · -- a writer: a Put of `Gen`'s key and value
    wp_apply wp_Keys as %ksl ⟨Hk, -⟩
    imod ownSlice_persist _ _ _ $$ Hk with #Hk
    wp_apply (wp_Gen ksl wks (by decide) (by decide)) as %p %Hp
    · iframe #
    (try wp_auto)
    iapply HΦ'
    imodintro
    unfold cacheInOk
    ipureintro
    unfold CacheIn
    rw [ite_cond_eq_true _ _ (eq_true (by word))]
    refine ⟨_, rfl, genIn_key _ (fun _ => Hp.1) (Or.inr (Or.inr (Or.inl rfl))) ?_, ?_⟩
    · have h := Hp.2
      simp only [genVals, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> simp only [h] <;> decide
    · exact ⟨p.Key', p.Val', by simp [decIn]⟩
  · -- a reader: a get of `cacheKey`'s key
    wp_apply github_com.goose_lang.primitive.wp_RandomUint64 as %n _
    wp_apply wp_cacheKey n as %k %Hk
    (try wp_auto)
    iapply HΦ'
    imodintro
    unfold cacheInOk
    ipureintro
    unfold CacheIn
    rw [ite_cond_eq_false _ _ (eq_false (by word))]
    refine ⟨_, k, rfl, genIn_key _ (fun _ => Hk) (Or.inl rfl) (by simp), by simp [decIn]⟩

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
-- 
