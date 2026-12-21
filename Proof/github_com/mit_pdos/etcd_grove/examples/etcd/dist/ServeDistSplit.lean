/- Lean-first (no Rocq counterpart).

**`Serve_dist.spec` from its two halves** (#84 part 2, step C, 2026-12-05): `Serve_dist.specOff` (auth off, with
`leasePeersOk`) and `Serve_dist.specOn` (auth on) give `Serve_dist.spec` under `leasePeersOk`. Both halves are
proved since 2026-12-19 (at `specN`'s slots: `specN_of_split`, `Serve_dist.wp_proof` in `ServeOnNCLinked.lean`); since
narrow R1 (2026-12-21) the auth-off half is `specOffNP`, without `leasePeersOk`, over the TTL contract
`leaseTimeToLive.specPeer` (`implOk_peerProto`), so `Serve_dist.wp_proof` takes no premise.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section split
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Serve_dist.spec_of_split (hlp : leasePeersOk) (hOn : Serve_dist.specOn (GF := GF) (hG := hG))
    (hOff : Serve_dist.specOff (GF := GF) (hG := hG)) : Serve_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl Hau
  cases hA : Γ.auth
  · wp_start_folded as Hpre
    icases Hpre with ⟨Hz, %Hp, Hm, #Hpin, Ha⟩
    unfold callerSupplied
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := Hp
    ihave #Hpin' : kvWlIsM Γ.auth Γ.kv wl $$ []
    · rw [hA]; iexact Hpin
    iapply (hOff s a ρ E₀ lg γn mid Γ wl hA hlp) $$ [Hz Hm Ha]
    · iframe Hpkg Hz Ha Hpin'
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hm
    iintro !> %err -
    iapply HΦ
    ipureintro; trivial
  · wp_start_folded as Hpre
    icases Hpre with ⟨Hz, %Hp, Hm, #Hpin, Ha⟩
    unfold callerSupplied
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Hp
    have h6' : ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl := by
      rcases h6 with h | h
      · exact absurd h (by decide)
      · exact h
    ihave #Hpin' : kvWlIsM Γ.auth Γ.kv wl $$ []
    · rw [hA]; iexact Hpin
    iapply (hOn s a ρ E₀ lg γn mid Γ wl hA (Hau hA)) $$ [Hz Hm Ha]
    · iframe Hpkg Hz Ha Hpin'
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6'⟩
      simp only [↓reduceIte]
      iexact Hm
    iintro !> %err -
    iapply HΦ
    ipureintro; trivial

/-- **`Serve_dist.specOff` at `Serve_dist.specN`'s slots** (#98 srvd-off, 2026-12-19): its text, the member
`memberUpL` holding its process fact `∃ γd, srvProcOk γn s mid γd` (`PC`) and its lease part without the peers' round
tripper `srvLeaseRdN` (`LR`). It asks less than `specOff` (`specOff_of_N`). Proved: `Serve_dist.specOffN_holds`
(`ServeDistOffLinked.lean`). -/
abbrev Serve_dist.specOffN : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  Γ.auth = false → leasePeersOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv⌝ ∗
      etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid) (PC := iprop(∃ γd, srvProcOk γn s mid γd))
        (LR := fun s E m => etcdstart.srvLeaseRdN s E m) ∗
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- **`Serve_dist.specOffN` without `leasePeersOk`** (narrow R1, 2026-12-21): its text without the deployment premise.
Proved over a TTL contract `leaseTimeToLive.specPeer`: `Serve_dist.specOffNP_holds` (`ServeDistOffLinked.lean`); it
gives `specOffN` (`specOffN_of_P`). -/
abbrev Serve_dist.specOffNP : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  Γ.auth = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv⌝ ∗
      etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid) (PC := iprop(∃ γd, srvProcOk γn s mid γd))
        (LR := fun s E m => etcdstart.srvLeaseRdN s E m) ∗
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- **`Serve_dist.specOn` at `Serve_dist.specN`'s slots** (#98 srvd-off, 2026-12-19): its text, the member
`memberUpOnL` at the process fact (`PC`) and `srvLeaseRdN` (`LR`). The auth-on half `Serve_dist.specN_of_split`
takes. -/
abbrev Serve_dist.specOnN : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  Γ.auth = true →
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv ∧ ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl⌝ ∗
      etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid) (PC := iprop(∃ γd, srvProcOk γn s mid γd))
        (LR := fun s E m => etcdstart.srvLeaseRdN s E m) ∗
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- `specOffN` gives `specOff`: the default member's parts give the narrowed ones (`srvPeerCtl_procOk`,
`srvLeaseRd_N`). -/
theorem Serve_dist.specOff_of_N (h : Serve_dist.specOffN (GF := GF) (hG := hG)) :
    Serve_dist.specOff (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl hA hlp
  iintro %Φ ⟨Hinit, Hlg, %Hp, Hm, Hwl, Ha⟩ HΦ
  ihave Hm' := ((etcdstart.memberUpL_PC_mono s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid)
      (etcdstart.srvPeerCtl_procOk γn s mid)).trans
    (etcdstart.memberUpL_LR_mono s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid) _
      fun E => etcdstart.srvLeaseRd_N s E Γ.kv.lm)) $$ Hm
  iapply (h s a ρ E₀ lg γn mid Γ wl hA hlp) $$ [Hinit Hlg Hm' Hwl Ha]
  · iframe Hinit Hlg Hwl Ha Hm'
    ipureintro
    exact Hp
  iexact HΦ

/-- `specOffNP` gives `specOffN` (whose `leasePeersOk` it does not use). -/
theorem Serve_dist.specOffN_of_P (h : Serve_dist.specOffNP (GF := GF) (hG := hG)) :
    Serve_dist.specOffN (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl hA _
  exact h s a ρ E₀ lg γn mid Γ wl hA

/-- `specN` gives `spec` (`Serve_dist.wp_proof_lit`'s argument, for any proof of `specN`): the default member's parts
give the narrowed ones. -/
theorem Serve_dist.spec_of_specN (h : Serve_dist.specN (GF := GF) (hG := hG)) :
    Serve_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl hau
  iintro %Φ ⟨Hinit, Hlg, %Hp, Hm, Hwl, Ha⟩ HΦ
  unfold callerSupplied
  have hmono : ∀ b : Bool,
      (if b then etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid)
        else etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid)) ⊢
      (if b then etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid)
          (PC := iprop(∃ γd, srvProcOk γn s mid γd)) (LR := fun s E m => etcdstart.srvLeaseRdN s E m)
        else etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid) (PC := iprop(∃ γd, srvProcOk γn s mid γd))
          (LR := fun s E m => etcdstart.srvLeaseRdN s E m)) := by
    intro b
    cases b
    · exact (etcdstart.memberUpL_PC_mono s ρ E₀ lg γn mid _ _ (etcdstart.srvPeerCtl_procOk γn s mid)).trans
        (etcdstart.memberUpL_LR_mono s ρ E₀ lg γn mid _ _ _ fun E => etcdstart.srvLeaseRd_N s E _)
    · exact (etcdstart.memberUpOnL_PC_mono s ρ E₀ lg γn mid _ _ _ (etcdstart.srvPeerCtl_procOk γn s mid)).trans
        (etcdstart.memberUpOnL_LR_mono s ρ E₀ lg γn mid _ _ _ _ fun E => etcdstart.srvLeaseRd_N s E _)
  ihave Hm' := hmono Γ.auth $$ Hm
  iapply (h s a ρ E₀ lg γn mid Γ wl hau) $$ [Hinit Hlg Hm' Hwl Ha]
  · unfold callerSupplied; iframe Hinit Hlg Hwl Ha Hm'
    ipureintro
    exact Hp
  iexact HΦ

/-- **`Serve_dist.specN` from its two halves at its slots** (#98 srvd-off, 2026-12-19): as `spec_of_split`; the
auth-off half without `leasePeersOk` (`specOffNP`, narrow R1, 2026-12-21). -/
theorem Serve_dist.specN_of_split (hOn : Serve_dist.specOnN (GF := GF) (hG := hG))
    (hOff : Serve_dist.specOffNP (GF := GF) (hG := hG)) : Serve_dist.specN (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl Hau
  cases hA : Γ.auth
  · wp_start_folded as Hpre
    icases Hpre with ⟨Hz, %Hp, Hm, #Hpin, Ha⟩
    unfold callerSupplied
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := Hp
    ihave #Hpin' : kvWlIsM Γ.auth Γ.kv wl $$ []
    · rw [hA]; iexact Hpin
    iapply (hOff s a ρ E₀ lg γn mid Γ wl hA) $$ [Hz Hm Ha]
    · iframe Hpkg Hz Ha Hpin'
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hm
    iintro !> %err -
    iapply HΦ
    ipureintro; trivial
  · wp_start_folded as Hpre
    icases Hpre with ⟨Hz, %Hp, Hm, #Hpin, Ha⟩
    unfold callerSupplied
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Hp
    have h6' : ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl := by
      rcases h6 with h | h
      · exact absurd h (by decide)
      · exact h
    ihave #Hpin' : kvWlIsM Γ.auth Γ.kv wl $$ []
    · rw [hA]; iexact Hpin
    iapply (hOn s a ρ E₀ lg γn mid Γ wl hA (Hau hA)) $$ [Hz Hm Ha]
    · iframe Hpkg Hz Ha Hpin'
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6'⟩
      simp only [↓reduceIte]
      iexact Hm
    iintro !> %err -
    iapply HΦ
    ipureintro; trivial

end split

end etcd_dist
end EtcdGrove
end Perennial
