/- Lean-first (no Rocq counterpart).

# P3: a generation's boot (`memberGen_boot.law`)

`memberGen_boot_law_holds` proves P3's law `memberGen_boot.law` (`MemberBoot.lean`) for any cluster names, server
configuration and id: `member_crash_boot`'s `hboot` is `fun L => memberGen_boot_law_holds ..`.

* a first start (`memberFirst`): `memberBoot_of_slice` (`etcdstart/AllocN.lean`) at the slice's names, its store
  index the store's log name (`memberFirst`'s `x = γs.slog`), lease mode `.none`, no compaction, `Φs` the store's
  floor facts, at the law's mask;
* a restart (`memberRestart`): `memberRestartFacts_alloc` (`etcdstart/Restart.lean`) at the law's mask (which holds
  `idClusterN`), the restarted KV names `kvCongr` to the cluster's through the stopped incarnation's
  (`memberRestart`'s `kvCongr ρo.rd.kv C.γk` and `restartNames`'s).

A linking module (`etc/tier-linking.txt`): it uses mvcc's linked `mvccApi_names_nonempty_law_holds`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBoot
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart

/-- The identifier cluster's namespace is inside the boot law's mask. -/
theorem idClusterN_sub_bootMask :
    (↑idClusterN : CoPset) ⊆ ⊤ \ ↑memberCrash.memberGenN := by
  unfold idClusterN memberCrash.memberGenN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "idutil_cluster" ≠ "memberGenSlot") p ⟨hp, h'⟩⟩

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **P3's `memberGen_boot.law` holds** (see the file header). -/
theorem memberGen_boot_law_holds (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) : memberGen_boot.law (GF := GF) C cfg id := by
  intro Hok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hkc, hklg, hpo, hns⟩ := Hok
  have γm : mvcc.api.MvccName := Classical.choice mvcc.api.mvccApi_names_nonempty_law_holds.1
  iintro #Hm Hg
  iunfold memberGen at Hg
  icases Hg with ⟨#Hcf, Hfirst | Hrest⟩
  · -- a first start: the slice's `memberBoot`
    iunfold memberFirst at Hfirst
    icases Hfirst with ⟨%x, %γs, %cok, %rev, %reg, %Hx, Hsl, Hwal⟩
    imod (memberBoot_of_slice C.γ C.ps C.ctxs C.bl reg C.issued C.cnt C.wn C.fs C.gen C.γk
        (fun _ => srvFloorFacts (GF := GF) γs.slog) id γm γs cok rev x Hx hiss hwn hfs hgen hc0 hch hlog hvs
        false hkc .none lease.runCfg_none hklg (fun h => nomatch h) hpo rfl hns
        (⊤ \ ↑memberCrash.memberGenN)) $$ Hm Hcf Hsl with ⟨%ρ, %Hρ, Hmb⟩
    imodintro
    ileft
    iexists ρ, _, _, reg
    isplitr [Hmb Hwal]
    · ipureintro; exact Hρ.2.2.2.2.2
    iframe Hmb Hwal
  · -- a restart: the new incarnation's names, `kvCongr` to the cluster's through the writer's
    iunfold memberRestart at Hrest
    icases Hrest with ⟨%ρo, %γ', ⟨%Hγ', %Hkc⟩, #Hrf, Himg⟩
    imod (memberRestartFacts_alloc mvcc.api.mvccApi_names_nonempty_law_holds γ' ρo id
        (⊤ \ ↑memberCrash.memberGenN) idClusterN_sub_bootMask) $$ Hrf with ⟨%ρ, %E₀, %Φs, %Hrn, Hrb⟩
    imodintro
    iright
    iexists ρo, ρ, E₀, Φs, γ'
    isplitr [Hrb Himg]
    · ipureintro; exact ⟨Hγ', Hrn, kvCongr_trans Hrn.2.1.symm Hkc⟩
    iframe Hrb Himg

end boot

end etcd_dist
end EtcdGrove
end Perennial

end
