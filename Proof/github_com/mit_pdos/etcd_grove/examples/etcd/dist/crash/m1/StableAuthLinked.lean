module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.StartAuth

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net client
open etcd_dist.view etcd_dist_client etcd_txnlin
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext] [GoLocalContext] [sem : go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The stable machines consume the client side of `clusterStartDC` in either
auth mode. The member shares remain with the crash proof. The auth workloads use either four principal machines,
one lease orchestrator, or (authAdmin) one orchestrator alone. -/
theorem etcd_start_stable_modes (d : Deployment) (hlegacy : d.NoMaint) (Hd : d.WellFormed) (boot : List LogEntry)
    (Hbf : BootFacts d boot) (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (c : ClusterNames)
    (Hc : c.γk.log0 = [[], []] ∧ c.γk.lm = lmOf d ∧ c.γk.cret = cretOf d ∧ c.NamesInj) :
    ⊢ regCtx (Gg := Gg) -∗ clusterFactsOf (GF := GF) c d.cfg.auth -∗
      (if d.cfg.auth then
        iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
          etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
          authHistView c.γk [srvAuthSt0])
      else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) -∗
      clientSvcFacts (cmsD d) (c.view d.cfg.auth) -∗
      ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) -∗
      ([∗list] a ∈ d.nodes.flatten, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS, authExpiryCap d.cfg.auth c.γk ∗
        ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + j)) ∗
        [∗list] n ↦ _x ∈ d.nodeList,
          startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + d.workloads.length + n) := by
  cases ha : d.cfg.auth with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hreg Hcf Hkv Hcs Hsl Hn
    imod (etcd_start_stable_legacy d hlegacy Hd ha boot Hbf Hrb hV hAs c Hc) $$ Hreg Hcf Hkv Hcs Hsl Hn with ⟨%ρ, H⟩
    imodintro
    iexists ρ
    isplitr
    · iunfold authExpiryCap
      iintro !> %hf
      contradiction
    iexact H
  | true =>
    rcases auth_class Hd ha with h5 | h6 | h12
    case inr.inr =>
      -- authAdmin (#101 item 6): `authAdminShare`, `authShare`'s parts but the principals; no client machine
      have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
      have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
      obtain ⟨-, w, hw, hk, hns⟩ := class_authAdmin Hd h12
      have hj : d.workloads[0]? = some w := by rw [hw]; rfl
      have hnl : d.nodeList = [] := nodeList_nil (by rw [hns]; simp)
      let ρ0 : RemoteGS := ⟨0, fun _ => none, fun _ _ => 0⟩
      simp only [↓reduceIte]
      iintro #Hreg #Hcf ⟨%hrl, Hetcd, Hview⟩ #Hcs #Hsl -
      obtain ⟨hlog, hlm, -, hinj⟩ := Hc
      let Γ : DistView := c.view true
      let γR : ServerRaftNames := ⟨c.γ, [], W64 0⟩
      ihave #Hlm := leaseMembers_of (Gg := Gg) d Hd c true $$ [Hcs Hsl]
      · isplitl []
        · iexact Hcs
        · iexact Hsl
      iunfold clusterFactsOf at Hcf
      iunfold etcdstart.clusterFacts at Hcf
      icases Hcf with ⟨-, -, -, -, -, #Hkvi, -⟩
      imod (show ⊢ |==> srvReqLogLb (GF := GF) γR [] by unfold srvReqLogLb; exact monoListLbOwn_nil _) with #HL0
      have hch := bootStOn_changes c.γk hlog (distPs d) _ hbl
      imodintro
      iexists ρ0
      isplitr
      · iunfold authExpiryCap
        iintro !> - %hr
        have hno : ∀ k : w64, k ≠ W64 12 → d.hasKind k = false := by
          intro k hk
          apply d.hasKind_false
          intro w hw e
          have hm : k ∈ d.workloads.map (·.kind) := List.mem_map.2 ⟨w, hw, e⟩
          rw [h12] at hm
          simp at hm
          exact hk hm
        rw [hlm, lmOf, hno _ (by decide), hno _ (by decide), hno _ (by decide)] at hr
        contradiction
      rw [hnl]
      isplitl [Hetcd Hview]
      · obtain ⟨ns', -, he⟩ := startShares_orch' (Gg := Gg) (ρ := ρ0) Hd (boot := boot) hj
        rw [hw]
        iapply BigSepL.bigSepL_singleton.2
        simp only [Nat.add_zero] at he ⊢
        rw [he, wlShareH_ne (by rw [hk]; decide), wlShare_authAdmin hk]
        iunfold authAdminShare
        iexists Γ, γR, kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))
        isplitr
        · ipureintro; exact ⟨rfl, hrl.symm, hinj.2, hch⟩
        isplitr
        · iexact Hlm
        isplitr
        · rw [show γR = ⟨c.γ, [], W64 0⟩ from rfl, show Γ.kv = c.γk from rfl]
          iexact Hkvi
        isplitr
        · iexact HL0
        rw [show Γ.kv = c.γk from rfl]
        iframe Hetcd
        iexact Hview
      · iapply BigSepL.bigSepL_nil.2; iempintro
    case inr.inl =>
      have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
      have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
      obtain ⟨-, w, hw, hk, hns⟩ := class_authLease Hd h6
      have hlmr : lmOf d = .revocable := lmOf_authLease h6
      have hj : d.workloads[0]? = some w := by rw [hw]; rfl
      have hnl : d.nodeList = [] := nodeList_nil (by rw [hns]; simp)
      let ρ0 : RemoteGS := ⟨0, fun _ => none, fun _ _ => 0⟩
      simp only [↓reduceIte]
      iintro #Hreg #Hcf ⟨%hrl, Hetcd, Hview⟩ #Hcs #Hsl -
      obtain ⟨hlog, hlm, -, hinj⟩ := Hc
      let Γ : DistView := c.view true
      let γR : ServerRaftNames := ⟨c.γ, [], W64 0⟩
      ihave #Hlm := leaseMembers_of (Gg := Gg) d Hd c true $$ [Hcs Hsl]
      · isplitl []
        · iexact Hcs
        · iexact Hsl
      iunfold clusterFactsOf at Hcf
      iunfold etcdstart.clusterFacts at Hcf
      icases Hcf with ⟨-, -, -, -, -, #Hkvi, -⟩
      imod (show ⊢ |==> srvReqLogLb (GF := GF) γR [] by unfold srvReqLogLb; exact monoListLbOwn_nil _) with #HL0
      have hax := bootStOn_absent c.γk hlog (distPs d) _ hbl go!"a/x"
      imod etcd_authlease.cell_boot c.γk _ hax $$ Hetcd with ⟨Hetcd, #Hex⟩
      imodintro
      iexists ρ0
      isplitr
      · iexact Hex
      rw [hnl]
      isplitl [Hetcd Hview]
      · obtain ⟨ns', -, he⟩ := startShares_orch' (Gg := Gg) (ρ := ρ0) Hd (boot := boot) hj
        rw [hw]
        iapply BigSepL.bigSepL_singleton.2
        simp only [Nat.add_zero] at he ⊢
        rw [he, wlShareH_ne (by rw [hk]; decide), wlShare_authLease hk]
        iunfold authLeaseShare
        iexists Γ, γR, kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))
        isplitr
        · ipureintro
          exact ⟨rfl, show c.γk.lm = _ by rw [hlm, hlmr], hrl.symm, hinj.2, hinj.1, hax⟩
        isplitr
        · iexact Hlm
        isplitr
        · rw [show γR = ⟨c.γ, [], W64 0⟩ from rfl, show Γ.kv = c.γk from rfl]
          iexact Hkvi
        isplitr
        · iexact HL0
        rw [show Γ.kv = c.γk from rfl]
        iframe Hetcd
        iexact Hview
      · iapply BigSepL.bigSepL_nil.2; iempintro
    have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
    have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
    obtain ⟨-, w, ns, hw, hk, hns, hlen⟩ := class_auth Hd h5
    have hnd := Hd.addrs.1
    simp only [Deployment.addrs, hns, List.flatten_cons, List.flatten_nil, List.append_nil] at hnd
    have hnsnd : ns.Nodup := (List.nodup_append.1 hnd).2.1
    have hj : d.workloads[0]? = some w := by rw [hw]; rfl
    have hns0 : d.nodes[0]? = some ns := by rw [hns]; rfl
    have hoth : ∀ (j' : Nat) (ns' : List GoString), d.nodes[j']? = some ns' → j' ≠ 0 → ns' = [] := by
      intro j' ns' h hne
      rw [hns] at h
      cases j' with
      | zero => exact absurd rfl hne
      | succ k => simp at h
    let eps := d.members.map Member.client
    rw [hns, List.flatten_cons, List.flatten_nil, List.append_nil]
    simp only [↓reduceIte]
    iintro #Hreg #Hcf ⟨%hrl, Hetcd, Hview⟩ #Hcs #Hsl Hn
    obtain ⟨hlog, hlm, -, hinj⟩ := Hc
    let Γ : DistView := c.view true
    let γR : ServerRaftNames := ⟨c.γ, [], W64 0⟩
    ihave #Hmem : membersAt (Gg := Gg) eps Γ $$ []
    · iapply membersAt_of_members
      rw [clusterMembersOf_eq]
      iexact Hcs
    ihave #Hlm := leaseMembers_of (Gg := Gg) d Hd c true $$ [Hcs Hsl]
    · isplitl []
      · iexact Hcs
      · iexact Hsl
    iunfold clusterFactsOf at Hcf
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨-, -, -, -, -, #Hkvi, -⟩
    imod (show ⊢ |==> srvReqLogLb (GF := GF) γR [] by unfold srvReqLogLb; exact monoListLbOwn_nil _) with #HL0
    have hch := bootStOn_changes c.γk hlog (distPs d) _ hbl
    -- the principals: the slot map, one call each; every principal machine's address at the principal service
    imod mapCtx_alloc (Gg := Gg) (I := GoString) ⊤ ns 1 hnsnd with ⟨%ρ, -, #Hmc, Hu⟩
    imod addrs_set_proto (Gg := Gg) ⊤
        (fun a => reqP (Gg := Gg) (ρ := ρ) (principalSvcG (Gg := Gg) Γ γR eps) a)
        (fun _ => repP (Gg := Gg) (ρ := ρ) (principalSvcG (Gg := Gg) Γ γR eps)) ns $$ Hreg Hn with #Ha
    imodintro
    iexists ρ
    isplitr
    · iunfold authExpiryCap
      iintro !> - %hr
      have hno : ∀ k : w64, k ≠ W64 5 → d.hasKind k = false := by
        intro k hk
        apply d.hasKind_false
        intro w hw e
        have hm : k ∈ d.workloads.map (·.kind) := List.mem_map.2 ⟨w, hw, e⟩
        rw [h5] at hm
        simp at hm
        exact hk hm
      rw [hlm, lmOf, hno _ (by decide), hno _ (by decide), hno _ (by decide)] at hr
      contradiction
    isplitl [Hetcd Hview Hu]
    · obtain ⟨ns', hns', he⟩ := startShares_orch' (Gg := Gg) (ρ := ρ) Hd (boot := boot) hj
      rw [hns0] at hns'
      cases hns'
      rw [hw]
      iapply BigSepL.bigSepL_singleton.2
      simp only [Nat.add_zero] at he ⊢
      rw [he, wlShareH_ne (by rw [hk]; decide), wlShare_auth hk]
      iunfold authShare
      iexists Γ, γR, kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))
      isplitr
      · ipureintro; exact ⟨rfl, hrl.symm, hinj.2, hch⟩
      isplitr
      · iexact Hlm
      isplitr
      · rw [show γR = ⟨c.γ, [], W64 0⟩ from rfl, show Γ.kv = c.γk from rfl]
        iexact Hkvi
      isplitr
      · iexact HL0
      rw [show Γ.kv = c.γk from rfl]
      iframe Hetcd
      iframe Hview
      iunfold principalsShare
      isplitr
      · iexact Hmc
      isplitr
      · ipureintro; rw [hlen]; rfl
      iapply BigSepL.bigSepL_sep_eqv.2
      isplitr
      · unfold svcAddr; iexact Ha
      · iapply (BigSepL.bigSepL_mono (Φ := fun _ a => budUnits (Gg := Gg) (ρ := ρ) a 1)
          (fun _ => budUnits_one (Gg := Gg) (ρ := ρ) _)) $$ Hu
    · have hX : ∀ (c' : Nat) (a : GoString), a ∈ ns →
          membersAt (Gg := Gg) eps Γ ∗ svcAddr (Gg := Gg) (ρ := ρ) (principalSvcG (Gg := Gg) Γ γR eps) a ⊢
            wlNodeShare (Gg := Gg) (ρ := ρ) w (W64 c') a eps := by
        intro c' a _
        rw [wlNodeShare_auth hk]
        iintro ⟨#Hm', #Ha'⟩
        iunfold authNodePre
        iexists Γ, γR
        isplitr
        · ipureintro; exact ⟨rfl, hinj.2⟩
        isplitl []
        · iexact Hm'
        · iexact Ha'
      iapply (nodes_of_sole (ρ := ρ) boot hj hns0 hoth (membersAt (Gg := Gg) eps Γ)
        (fun a => svcAddr (Gg := Gg) (ρ := ρ) (principalSvcG (Gg := Gg) Γ γR eps) a) hX)
      imodintro
      isplitl []
      · iexact Hmem
      · unfold svcAddr; iexact Ha

/-- The original instance used by nonrevocable deployments. -/
theorem etcd_start_stable_nonrevocable (d : Deployment) (hlegacy : d.NoMaint) (Hd : d.WellFormed) (_hnr : lmOf d ≠ .revocable) (boot : List LogEntry)
    (Hbf : BootFacts d boot) (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (c : ClusterNames)
    (Hc : c.γk.log0 = [[], []] ∧ c.γk.lm = lmOf d ∧ c.γk.cret = cretOf d ∧ c.NamesInj) :
    ⊢ regCtx (Gg := Gg) -∗ clusterFactsOf (GF := GF) c d.cfg.auth -∗
      (if d.cfg.auth then
        iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
          etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
          authHistView c.γk [srvAuthSt0])
      else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) -∗
      clientSvcFacts (cmsD d) (c.view d.cfg.auth) -∗
      ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) -∗
      ([∗list] a ∈ d.nodes.flatten, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS,
        ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + j)) ∗
        [∗list] n ↦ _x ∈ d.nodeList,
          startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + d.workloads.length + n) := by
  iintro Hreg Hcf Hkv Hcs Hsl Hn
  imod (etcd_start_stable_modes d hlegacy Hd boot Hbf Hrb hV hAs c Hc) $$ Hreg Hcf Hkv Hcs Hsl Hn with ⟨%ρ, -, H⟩
  imodintro
  iexists ρ
  iexact H

end Perennial.EtcdGrove.etcd_dist

#print axioms Perennial.EtcdGrove.etcd_dist.etcd_start_stable_modes
