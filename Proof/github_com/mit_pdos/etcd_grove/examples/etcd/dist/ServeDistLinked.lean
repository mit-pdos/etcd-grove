/-
**`Serve_dist.spec` from the interim axiom** (etcd-grove#94 pinH, interp-reach, 2026-12-16; ledger of that date,
"`Serve_dist`: the process fact for the peer control"). The axiom `Serve_dist.wp_proof` states `Serve_dist.specN`,
whose member holds its process fact `∃ γd, srvProcOk γn s mid γd` where `Serve_dist.spec`'s holds the peer control
`srvPeerCtl γn s mid`; the peer control gives the process fact (`etcdstart.srvPeerCtl_procOk`), so `Serve_dist.spec`
follows, the precondition weakened (`etcdstart.memberUpL_PC_mono`, `memberUpOnL_PC_mono`). (#94 interp-reach servedist,
2026-12-19) Likewise the lease slot: `specN`'s member holds `etcdstart.srvLeaseRdN` where `Serve_dist.spec`'s holds
`srvLeaseRd` (`srvLeaseRd_N`, `memberUpL_LR_mono`, `memberUpOnL_LR_mono`). Linking (CLAUDE.md,
"Import tiers"): it applies an axiom of a proof module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The member of `Serve_dist.spec`'s precondition gives `Serve_dist.specN`'s (the peer control's process fact; since
2026-12-19 also the lease part without the peers' round tripper, `srvLeaseRd_N`). -/
theorem memberUpIf_procOk (b : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName) :
    (if b then etcdstart.memberUpOnL s ρ E₀ lg γn mid γa m γl else etcdstart.memberUpL s ρ E₀ lg γn mid m γl) ⊢
      (if b then etcdstart.memberUpOnL s ρ E₀ lg γn mid γa m γl (PC := iprop(∃ γd, srvProcOk γn s mid γd))
          (LR := fun s E m => etcdstart.srvLeaseRdN s E m)
        else etcdstart.memberUpL s ρ E₀ lg γn mid m γl (PC := iprop(∃ γd, srvProcOk γn s mid γd))
          (LR := fun s E m => etcdstart.srvLeaseRdN s E m)) := by
  cases b
  · exact (etcdstart.memberUpL_PC_mono s ρ E₀ lg γn mid m γl (etcdstart.srvPeerCtl_procOk γn s mid)).trans
      (etcdstart.memberUpL_LR_mono s ρ E₀ lg γn mid m γl _ fun E => etcdstart.srvLeaseRd_N s E m)
  · exact (etcdstart.memberUpOnL_PC_mono s ρ E₀ lg γn mid γa m γl (etcdstart.srvPeerCtl_procOk γn s mid)).trans
      (etcdstart.memberUpOnL_LR_mono s ρ E₀ lg γn mid γa m γl _ fun E => etcdstart.srvLeaseRd_N s E m)

/-- **`Serve_dist.spec`**, the interim axiom's statement until 2026-12-16, from `Serve_dist.wp_proof`
(`Serve_dist.specN`; see the file header). -/
theorem Serve_dist.wp_proof_lit [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.lease.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [_root_.Perennial.os.Assumptions] :
    Serve_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl hau
  iintro %Φ ⟨Hinit, Hlg, %Hp, Hm, Hwl, Ha⟩ HΦ
  unfold callerSupplied
  ihave Hm' := memberUpIf_procOk Γ.auth s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid) $$ Hm
  iapply (Serve_dist.wp_proof s a ρ E₀ lg γn mid Γ wl hau) $$ [Hinit Hlg Hm' Hwl Ha]
  · unfold callerSupplied; iframe Hinit Hlg Hwl Ha Hm'
    ipureintro
    exact Hp
  iexact HΦ

end link

end etcd_dist
end EtcdGrove
end Perennial
