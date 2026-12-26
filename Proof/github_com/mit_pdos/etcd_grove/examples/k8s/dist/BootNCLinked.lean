/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the well-formed deployments' boots, with no crash (moved out of `BootLinked.lean`, 2026-12-25)

`k8sBootNC_holds`, unchanged (`BootLinked.lean`'s header describes its proof). It boots the members with no crash, which the crash theorem
(`CrashBootLinked.lean`) does not need. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootBadNCLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.k8s

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **`K8sBootNC`** (see the file header): the start `k8s_startG` at `localDummy` (its updates are global),
then each machine's boot from its share: members by `member_boot_dist` (lease mode `.none`), orchestrators by
`orchBootK`, client machines by `nodeBootK`. -/
theorem k8sBootNC_holds : K8sBootNC := by
  intro gctx lctx sem srvA k8sA d Hd σs σo σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩ := Hp
  have hrb : receiptBound etcd_dist.etcdDistGF ≤ 2 ^ 48 := by unfold etcd_dist.etcdSteps at hb; exact hb
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcd_dist.etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  have hauth : d.cluster.cfg.auth = false := Hd.2.1
  have hsl : σs.length = d.cluster.members.length := Hσs.1
  letI reg₀ : k8s.CompactorRegistry := ⟨default⟩
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  imod (k8s_startG (GF := etcd_dist.etcdDistGF) localDummy
      (by
        intro L ρ
        letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
        exact github_com.mit_pdos.etcd_grove.examples.lib.remote.Do.wp_proof_svc EtcdGrove.remote.wp_attempt
          EtcdGrove.remote.wp_hang github_com.goose_lang.primitive.wp_NewProph
          github_com.goose_lang.primitive.ProphId.wp_ResolveU64)
      (by
        intro L reg
        letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
        intro _ _ upd
        exact wp_StoreCodec (GF := etcd_dist.etcdDistGF) (reg := reg) upd)
      d Hd boot Hbf hrb hV) $$ Hreg Hs with ⟨HM, HO, HN⟩
  let MS : Nat → IProp etcd_dist.etcdDistGF := fun i => iprop(∃ c,
    etcd_dist.memberShareD c lease.Mode.none d.cluster (etcd_dist.distPs d.cluster) (etcd_dist.distCtxs d.cluster) boot i)
  let OS : Nat → IProp etcd_dist.etcdDistGF := fun j => iprop(∀ L : GooseLocalGS etcd_dist.etcdDistGF,
    ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ →
    ∀ reg : EtcdGrove.k8s.CompactorRegistry,
    letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩;
    orchShareK (GF := etcd_dist.etcdDistGF) (reg := reg) (cO (GF := etcd_dist.etcdDistGF)) d (W64 (Int.ofNat j)))
  let NS : Nat → IProp etcd_dist.etcdDistGF := fun n => iprop(∀ L : GooseLocalGS etcd_dist.etcdDistGF,
    ⌜@ThreadGS.threadBound etcd_dist.etcdDistGF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ →
    ∀ reg : EtcdGrove.k8s.CompactorRegistry,
    letI : HeapGS HasLC.hasLC etcd_dist.etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩;
    iprop(k8s.regAuth (reg := reg) (∅ : GMap GoString GName) ==∗
      nodeShareK (GF := etcd_dist.etcdDistGF) (sN (GF := etcd_dist.etcdDistGF))
        (cN (GF := etcd_dist.etcdDistGF) (reg := reg)) d (W64 (Int.ofNat n))))
  let m := σs.length
  let Ps : Nat → IProp etcd_dist.etcdDistGF := fun i =>
    if i < m then MS i else if i < m + orchCount then OS (i - m) else NS (i - m - orchCount)
  have hA : (σs.mapIdx fun i σ => (serverProg d i, σ)).length = m := by simp [m]
  have hB : (σo.mapIdx fun j σ => (orchProg d j, σ)).length = orchCount := by simp [Hσo.1]
  have hC : (σn.mapIdx fun n σ => (nodeProg d n, σ)).length = d.nodeCount := by simp [Hσn.1]
  imodintro
  iexists Ps
  isplitr
  · ipureintro
    intro i mc hmc
    have hbl := Hbinlog mc.2 (machines_env (List.mem_of_getElem? hmc))
    unfold machines at hmc
    rcases Nat.lt_or_ge i m with hi | hi
    · rw [List.getElem?_append_left (by simp [List.length_append, hA]; omega),
        List.getElem?_append_left (by omega)] at hmc
      rw [List.getElem?_mapIdx] at hmc
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
      obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
      have hi' : i < d.cluster.members.length := hsl ▸ hiσ
      have Hst := Hσs.2 (d.cluster.members[i], σs[i]) (List.mem_iff_getElem.mpr
        ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)
      show Net.DistBootWpSLT _ _ _ _ _ (if i < m then MS i else _)
      rw [ite_eq_left hi]
      exact etcd_dist.server.member_boot_none d.cluster Hd.1 boot Hbf Henv Hfips Hmux i d.cluster.members[i] (List.getElem?_eq_getElem hi') σs[i] Hst
        (HEnv σs[i] (List.getElem_mem hiσ)) hbl
        -- (#99 gate (C)) the #99 premises, proved
        (fun L => EtcdGrove.CorruptionCheck.corruptLinks_law_holds (hG := ⟨inferInstance, etcd_dist.atCtx L⟩))
    · rcases Nat.lt_or_ge i (m + orchCount) with hi2 | hi2
      · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
        rw [List.getElem?_append_left (by simp [List.length_append, hA, hB]; omega),
          List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left, List.getElem?_mapIdx] at hmc
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
        show Net.DistBootWpSLT _ _ _ _ _ (if m + j < m then MS (m + j) else
          if m + j < m + orchCount then OS (m + j - m) else NS (m + j - m - orchCount))
        rw [ite_eq_right (by omega), ite_eq_left hi2, Nat.add_sub_cancel_left]
        exact orchBootK d Hfips j σ hbl
      · obtain ⟨n, rfl⟩ : ∃ n, i = m + orchCount + n := ⟨i - (m + orchCount), by omega⟩
        rw [List.getElem?_append_right (by simp [List.length_append, hA, hB]), List.length_append, hA, hB,
          Nat.add_sub_cancel_left, List.getElem?_mapIdx] at hmc
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hmc
        show Net.DistBootWpSLT _ _ _ _ _ (if m + orchCount + n < m then MS (m + orchCount + n) else
          if m + orchCount + n < m + orchCount then OS (m + orchCount + n - m)
          else NS (m + orchCount + n - m - orchCount))
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show m + orchCount + n - m - orchCount = n by omega]
        exact nodeBootK d Hfips n σ hbl
  · unfold machines
    iapply BigSepL.bigSepL_append.2
    isplitl [HM HO]
    · iapply BigSepL.bigSepL_append.2
      isplitl [HM]
      · iapply (idx_bigSepL Ps d.cluster.members _ (by rw [hA]; exact hsl.symm))
        iapply (BigSepL.bigSepL_mono (Φ := fun i _ => MS i) (Ψ := fun i _ => Ps i) (fun {k x} hk => by
          have hk' : k < m := by have := (List.getElem?_eq_some_iff.1 hk).1; simp only [m]; omega
          show MS k ⊢ (if k < m then MS k else _)
          rw [ite_eq_left hk'])) $$ HM
      · rw [hA]
        iapply (range_bigSepL_idx (fun j => Ps (j + m)) orchCount _ hB)
        iapply (BigSepL.bigSepL_mono (Φ := fun _ j => OS j) (Ψ := fun _ j => Ps (j + m)) (fun {k x} hk => by
          obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
          simp only [List.getElem_range]
          simp only [List.length_range] at hk1
          show OS k ⊢ (if k + m < m then MS (k + m) else
            if k + m < m + orchCount then OS (k + m - m) else NS (k + m - m - orchCount))
          rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel])) $$ HO
    · rw [List.length_append, hA, hB]
      iapply (range_bigSepL_idx (fun n => Ps (n + (m + orchCount))) d.nodeCount _ hC)
      iapply (BigSepL.bigSepL_mono (Φ := fun _ n => NS n) (Ψ := fun _ n => Ps (n + (m + orchCount)))
        (fun {k x} hk => by
        obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
        simp only [List.getElem_range]
        show NS k ⊢ (if k + (m + orchCount) < m then MS (k + (m + orchCount)) else
          if k + (m + orchCount) < m + orchCount then OS (k + (m + orchCount) - m)
          else NS (k + (m + orchCount) - m - orchCount))
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show k + (m + orchCount) - m - orchCount = k by omega])) $$ HN


end k8s_dist
end EtcdGrove
end Perennial

end
