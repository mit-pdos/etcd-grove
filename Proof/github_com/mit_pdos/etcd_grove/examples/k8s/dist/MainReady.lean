/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/MainReady.lean` (K12 S4): the checks,
`AwaitCluster`'s read at the cluster share, then `RunStore` at its precondition (`storeOrchShare`) or
`RunCompactor` at `cO`, over their specs (`RunCompactor`'s a draft).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.MainReady
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunCompactor
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitCluster

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

set_option hygiene false in
/-- An `ended(...)` return: the post is `True`. -/
local macro "end_exit" : tactic =>
  `(tactic| (wp_apply hEnd as %r -; (try wp_auto); iapply HΦ; all_goals itrivial))

theorem MainReady.wp_proof (cO : List GoString → IProp GF)
    (hAC : AddrCount.spec (GF := GF) (hG := hG))
    (hSC : storeClients.spec (GF := GF) (hG := hG))
    (hEnd : ended.spec (GF := GF) (hG := hG))
    (hAw : etcd_dist_client.AwaitCluster.spec (GF := GF) (hG := hG))
    (hRS : RunStore.spec (GF := GF) (hG := hG))
    (hRC : RunCompactor.spec (GF := GF) (hG := hG) cO) :
    MainReady.spec (GF := GF) (hG := hG) cO := by
  intro π w eps addrs epsL addrsL obs hw hpe hm
  obtain ⟨hWE, hTB, hRB, hAs⟩ := hm
  wp_start as ⟨Htok, #Heps, #Haddrs, Hobs, Hsh⟩
  iunfold wlShareK at Hsh
  icases Hsh with ⟨%Γ, Hcl, Harm⟩
  iunfold clusterShare at Hcl
  icases Hcl with ⟨%Hauth, #Hms, #Hrd⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hl0, -⟩
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_auto
  wp_if_destruct
  · end_exit
  wp_apply hAC
  wp_if_destruct <;> (try end_exit)
  rename_i hen
  have hlen := len_of addrsL addrs _ Hal Hif
  wp_apply (hAw eps epsL Γ hWE hTB hpe Hauth) $$ [Hl0] as %ok Hl0
  · iframe #; iframe
  cases ok
  · simp only [Bool.not_false]
    wp_auto
    end_exit
  simp only [Bool.not_true]
  wp_auto
  wp_if_destruct
  · -- the store
    have h0 := Hif
    have hk : w.kind = storeKind := h0
    have hs := hw.1 hk
    have hac := addrCount_store w hs
    obtain ⟨-, hc, hwt, ho, hwo, hsc1, hsclt, ha1, hasc, -, -, hops⟩ := hs
    rw [show (if w.kind = storeKind then storeOrchShare Γ epsL addrsL
        else if w.kind = compactorKind then cO addrsL else iprop(True)) = storeOrchShare (GF := GF) Γ epsL addrsL
        by rw [ite_eq_left hk]]
    iunfold storeOrchShare at Harm
    icases Harm with ⟨%c, %Q, %E, %HE, Hap, Hseeds, Hcontract⟩
    ihave #Pd : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist $$ []
    · iPkgInit
    ihave Hcontract := storeContract_close c Q E addrsL
      (isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist) $$ [Hcontract]
    · iframe Pd Hcontract
    iunfold storeContract at Hcontract
    have hsum : sint.Z (w.clients + w.watchers) = sint.Z w.clients + sint.Z w.watchers :=
      sum_nowrap _ _ hc hwt hsclt
    wp_if_destruct
    · exfalso
      have h1 : sint.Z (W64 1) = 1 := by decide
      omega
    wp_apply hSC
    wp_if_destruct
    · exfalso
      unfold Workload.storeClients at hasc
      omega
    ihave #Hcci : context.isClosedchanInit $$ []
    · iapply context.isClosedchanInit_of_init; iPkgInit
    have hcl : sint.Z w.clients + sint.Z w.watchers ≤ addrsL.length := by
      unfold Workload.storeClients at hac; omega
    wp_apply (hRS w.val eps addrs epsL addrsL obs Γ c Q E hAs hWE Hauth hTB hRB hpe HE
      hc hwt ho hwo hsclt hcl hops) $$ [Hl0 Hap Hseeds Hcontract Hobs] as %r Hl0
    · iframe #
      iframe
    iapply HΦ; all_goals itrivial
  · -- the compactor, or no workload
    wp_if_destruct
    · rename_i hk0
      have hk0' : ¬ w.kind = storeKind := hk0
      have hk : w.kind = compactorKind := Hif
      have hco := hw.2 hk
      rw [show (if w.kind = storeKind then storeOrchShare Γ epsL addrsL
          else if w.kind = compactorKind then cO addrsL else iprop(True)) = cO addrsL
          by simp only [eq_false hk0', eq_true hk, ↓reduceIte]]
      iunfold storeObsOk at Hobs
      icases Hobs with ⟨#HR, -⟩
      wp_apply (hRC w addrs addrsL obs.Ready' hco) $$ [Hl0 Harm] as %r -
      · iframe #
        iframe
      iapply HΦ; all_goals itrivial
    · end_exit

end proof

end k8s_dist
end EtcdGrove
end Perennial
