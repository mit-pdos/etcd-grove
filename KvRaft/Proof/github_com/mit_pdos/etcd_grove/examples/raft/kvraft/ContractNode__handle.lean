/-
The proof of `KvRaft/Spec/.../kvraft/ContractNode__handle.lean` (#64 M5): a `ReqDisrupt` request's payload
holds two words (its fact, `reqOk_disrupt`), read with `getUint64` and given back; if the first is 3 the
replica restarts in contract mode (`ContractNode.restart`), with no answer's fact to give (`ansOk_other`);
otherwise, and for every other kind, the request is `c.n`'s `Node.handle` (`isNodeSC_isNodeS`), its
result returned as it is.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ContractNode__handle
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ContractNode__restart
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Node__handle
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.getUint64

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem ContractNode.handle.wp_proof (F : KvFacts GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF)
    (cf : GoInterface → List w8 → IProp GF)
    (wp_restart : ContractNode.restart.spec (GF := GF) (hG := hG) F rep stp)
    (wp_handle : Node.handle.spec (GF := GF) (hG := hG) F rep stp cf)
    (wp_getUint64 : getUint64.spec (GF := GF) (hG := hG)) :
    ContractNode.handle.spec (GF := GF) (hG := hG) F rep stp cf := by
  intro c γ N id kind p pl dq tmo Hpl
  wp_start as ⟨#Hc, #Hcl, #Hcc, Hp, #Hok⟩
  ihave #Hc0 := Hc
  iunfold isContractNode at Hc0
  icases Hc0 with ⟨%nd, #Hcn, #Hnd⟩
  ihave #HndS := isNodeSC_isNodeS F rep stp nd γ N id $$ Hnd
  try wp_auto
  wp_if_destruct
  · -- ReqDisrupt: its two words
    ihave %Hd : ⌜∃ what to : w64, pl = u64Le what ++ u64Le to⌝ $$ [Hok]
    · rw [reqOk_disrupt]; iexact Hok
    obtain ⟨what, to, rfl⟩ := Hd
    wp_apply wp_getUint64 p dq what (u64Le to) $$ [$Hpkg $Hp] as %r1 ⟨Hr1, Hback1⟩
    try wp_auto
    rw [← List.append_nil (u64Le to)]
    wp_apply wp_getUint64 r1 dq to [] $$ [$Hpkg $Hr1] as %r2 ⟨Hr2, Hback2⟩
    ihave Hr1 := Hback2 $$ Hr2
    ihave Hp := Hback1 $$ Hr1
    rw [List.append_nil] at *
    try wp_auto
    wp_if_destruct
    · -- what = 3: the replica restarted in contract mode
      wp_apply wp_restart c γ N id $$ [$Hpkg $Hc]
      try wp_auto
      iapply HΦ
      iright
      iexists []
      rw [ansOk_other F id (W8 4) _ [] (by decide) (by decide)]
      ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      iframe Hnil
      ipureintro; rfl
    try wp_auto
    wp_apply wp_handle nd γ N id _ p _ dq tmo Hpl $$ [$Hpkg $HndS $Hcl $Hcc $Hp $Hok] as %ans %good Hres
    try wp_auto
    iapply HΦ
    iexact Hres
  try wp_auto
  wp_apply wp_handle nd γ N id kind p pl dq tmo Hpl $$ [$Hpkg $HndS $Hcl $Hcc $Hp $Hok] as %ans %good Hres
  try wp_auto
  iapply HΦ
  iexact Hres

end proof

end kvraft
end EtcdGrove
end Perennial
