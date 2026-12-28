/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/localCheck.lean`. Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.localCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthGet

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem localCheck.wp_proof
    (wp_healthGet : healthGet.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    localCheck.spec (GF := GF) (hG := hG) := by
  intro hep path mayStop st tr cnt hp hms
  wp_start as ⟨#Hh, #Htr, #Hcnt⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold healthLocalAt at Hh
  icases Hh with ⟨%hhost, %γt, %g, #Hproto⟩
  have hhd : path.head? = some (W8 47) := by
    simp only [etcdhttp.healthSerPaths, etcdhttp.healthSurePaths, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
  imod (http.reqTicket_alloc (GF := GF)) with ⟨%t, Ht⟩
  (try wp_auto)
  wp_apply (wp_healthGet tr hep path (healthProto st γt g) t hhost hhd (fun h => h)) $$ [$Ht]
    as %code %ok #Hres
  · iframe #
    imodintro; iapply healthProto_req
  cases ok
  · (try wp_auto)
    iapply HΦ; itrivial
  ihave ⟨%w, #Hw⟩ := Hres $$ %rfl
  icases Hw with ⟨-, %h5⟩
  have h5' : mayStop = false → code ≠ W64 503 := fun h => (hms h).elim
    (fun hs => (List.mem_append.1 hp).elim (h5.1 hs) h5.2) h5.2
  (try wp_auto)
  have hc : mayStop = true ∨ code ≠ W64 503 := by
    cases mayStop
    · exact Or.inr (h5' rfl)
    · exact Or.inl rfl
  rcases hc with rfl | hne
  all_goals (try wp_if_destruct)
  all_goals (try exact absurd rfl hne)
  all_goals (try simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte])
  all_goals (
  iunfold isHealthCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ _ (healthCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
  iunfold healthCountInv at Hinv
  icases Hinv with ⟨%f, %l, Hf, Hl⟩
  (try wp_auto)
  wp_apply wp_Unlock γ _ (healthCountInv cnt) $$ [Hown Hf Hl]
  · iframe Hmu Hown
    inext
    iapply healthCountInv_close cnt f (l + W64 1)
    iframe Hf Hl
  (try wp_auto)
  iapply HΦ; itrivial)

end

end etcd_dist_client
end EtcdGrove
end Perennial
