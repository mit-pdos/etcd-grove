/- Lean-first (no Rocq counterpart).

`hraftnet.Client`'s proof (notes/dsv-hraft.md, "The deployment"): `WellFormed(d)` (true: `K.hD`), the
client index below `len(d.Clients)` (`c < K.D.nc`), then `client(d, c)`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Client
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.client
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.WellFormed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS] [ρ : RemoteGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem Client.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF))
    (wp_client : client.spec (GF := GF) (hG := hG)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro K v c N hc hN
  wp_start as ⟨#Hmu, Hun, #Hd, %Hss, #Hdi, #Hid, Hseq, #Has, #Hra, %Hbud⟩
  ihave #Hd' := Hd
  iunfold hraft_dist.deployRepr at Hd'
  icases Hd' with ⟨-, #Hcl⟩
  ihave %Hal := ownSlice_len _ _ _ $$ Hcl
  have hnc2 : K.D.nc ≤ 8 := K.hD.nc_le
  have hul : uint.Z v.Clients'.len = K.D.nc := by
    have h3 : ((sint.nat v.Clients'.len : Nat) : Int) = sint.Z v.Clients'.len :=
      Int.toNat_of_nonneg Hal.2
    have h4 : K.D.nc = sint.nat v.Clients'.len := Hal.1
    have : 0 ≤ sint.Z v.Clients'.len := Hal.2
    have : sint.Z v.Clients'.len = K.D.nc := by omega
    word
  have hlt : ¬ uint.Z v.Clients'.len ≤ uint.Z (W64 (c : Int)) := by
    rw [hul]; have : uint.Z (W64 (c : Int)) = c := by word
    omega
  wp_auto
  wp_apply (wp_WellFormed v K.D) $$ []
  · iframe #
  rw [decide_eq_true K.hD]
  (try wp_auto)
  simp only [hlt, decide_false]
  (try wp_auto)
  wp_apply (wp_client K v c N hc hN) $$ [$Hmu $Hun $Hseq] as ⟨⟩
  iframe #
  ipureintro; exact ⟨Hss, Hbud⟩

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
