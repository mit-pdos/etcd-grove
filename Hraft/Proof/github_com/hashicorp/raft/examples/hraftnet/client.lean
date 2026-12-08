/-
`hraftnet.client`'s proof (notes/dsv-hraft.md, S5f): `Register()`, then `remote.ServeClient` at `d.Clients[c]`
with a fresh `Sys` (its connections `serverConns(d)`, a random first server) and the operation `op` (`Sys.op`, over the
system's state `sysTok`: its counter, below the calls the address served, `budUsed_add`).
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.client
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Sys__op
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.serverConns
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.attempt
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rnd
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Register
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.KitCodecDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot rpctransport service

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS] [ρ : RemoteGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [rpcsem : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Assumptions]
variable [net.rpc.Assumptions] [net.Assumptions]
variable [rmsem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

set_option goose.wp.extras true

/-- Client `c`'s system at its address `a`: a `*Sys` of client `c`, its connections, a server, its count
`seq` with the counter `seqOwn` at `seq + 1`, at most the calls `m` the address served. -/
def sysTok (K : HCluster GF) (c : Nat) (a : GoString) (sys : GoInterface) : IProp GF :=
  iprop(∃ (s : Loc) (sv : Sys) (m : Nat), ⌜sys = interface.mkOk (go.GoType.PointerType Sys.ty) #s⌝ ∗
    s ↦ sv ∗ ⌜sv.c' = W64 (c : Int) ∧ 1 ≤ uint.nat sv.j' ∧ uint.nat sv.j' ≤ K.D.ns ∧ uint.nat sv.seq' ≤ m⌝ ∗
    sysConns K sv.conns' ∗ seqOwn K.g c (uint.nat sv.seq' + 1) ∗ budUsed (Gg := hG.goose_globalGS) a m)

theorem client.wp_proof
    (wp_op : Sys.op.spec (GF := GF) (hG := hG))
    (wp_serverConns : serverConns.spec (GF := GF) (hG := hG))
    (wp_attempt : attempt.spec (GF := GF))
    (wp_rnd : rnd.spec (GF := GF))
    (wp_Register : Register.spec (GF := GF))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_ServeClient : ServeClient.spec (GF := GF) (hG := hG) (I := HIn) (O := HOut)) :
    client.spec (GF := GF) (hG := hG) := by
  intro K v c N hc hN
  wp_start as ⟨#Hmu, Hun, #Hd, %Hss, #Hdi, #Hid, Hseq, #Has, #Hra, %Hbud⟩
  have hns1 := K.hD.ns_pos
  have hns2 : K.D.ns ≤ 255 := K.hD.ns_le
  have hnc2 : K.D.nc ≤ 256 := K.hD.nc_le
  ihave #Hd' := Hd
  iunfold hraft_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hcasl⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  ihave %Hal := ownSlice_len _ _ _ $$ Hcasl
  have hul : uint.Z v.Servers'.len = K.D.ns := by
    have h3 : ((sint.nat v.Servers'.len : Nat) : Int) = sint.Z v.Servers'.len :=
      Int.toNat_of_nonneg Hls.2
    have h4 : K.D.ns = sint.nat v.Servers'.len := Hls.1
    have : 0 ≤ sint.Z v.Servers'.len := Hls.2
    have : sint.Z v.Servers'.len = K.D.ns := by omega
    word
  have hcl : sint.Z v.Clients'.len = K.D.nc := by
    have h3 : ((sint.nat v.Clients'.len : Nat) : Int) = sint.Z v.Clients'.len :=
      Int.toNat_of_nonneg Hal.2
    have h4 : K.D.nc = sint.nat v.Clients'.len := Hal.1
    omega
  wp_auto
  wp_apply wp_Register $$ [$Hmu $Hun] as #Hcod
  ipersist c
  ipersist d
  ihave #Hdf := d
  iStructNamed Hdf
  ihave #Hrp : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Hrt : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  (try wp_auto)
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    rw [hcl]; constructor <;> word
  rw [ite_eq_left hb]
  list_elem K.D.clients c as a
  wp_apply wp_load_slice_index v.Clients' (sint.Z (W64 (c : Int))) K.D.clients _ a hb.1 $$ [] as -
  · iframe #
    ipureintro
    rw [show (sint.Z (W64 (c : Int))).toNat = c by word]
    exact Ha_lookup
  have ha : a = K.D.clients.getD c go!"" := by simp [List.getD_eq_getElem?_getD, Ha_lookup]
  subst ha
  (try wp_auto)
  wp_apply (wp_Codec K.g.st) as %cd #Hcd
  wp_apply wp_attempt as %d -
  wp_apply (wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (regR K.g.st)) (W64 (c : Int))
    (K.D.clients.getD c go!"") _ _ cd d (sysTok K c (K.D.clients.getD c go!""))) $$ [Hseq] as ⟨⟩
  iframe #
  isplitr
  · iapply codecOk_wireOk $$ Hcd
  isplitr
  · iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Ψ
    iintro !> %Φo ⟨Htok, Hupd, Hu⟩ HΦo
    iunfold sysTok at Htok
    icases Htok with ⟨%sp, %sv, %m, %Hsys, Hs, %Hsv, #Hconns, Hseq, Hused⟩
    subst Hsys
    obtain ⟨hsc, hj1, hj6, hsm⟩ := Hsv
    ihave ⟨Hused, %Hle⟩ := budUsed_add (Gg := hG.goose_globalGS) _ m $$ Hused Hu
    have hm : m + 1 ≤ N := Hle N Hbud.1
    have hcn : uint.nat sv.c' = c := by rw [hsc]; word
    ihave #Henv : cliEnv K $$ []
    · unfold cliEnv; iframe #; ipureintro; exact Hss
    have hiv : (regR.vals (GF := GF) (Gg := hG.goose_globalGS) K.g.st).iv i =
        interface.mkOk In.ty #(inS i) := rfl
    rw [hiv]
    wp_auto
    rw [← hcn]
    wp_apply (wp_op K sp sv i Ψ (by omega) (by omega) hj1 hj6) $$ [$Henv $Hs $Hconns $Hid $Hseq $Hupd]
      as %o ⟨⟨%sv', Hs, %Hsv'⟩, Hseq, Hres⟩
    obtain ⟨hc', hcn', hsq', hj1', hj6'⟩ := Hsv'
    (try wp_auto)
    iapply HΦo
    isplitl [Hs Hseq Hused]
    · unfold sysTok
      iexists sp, sv', m + 1
      have hs1 : uint.nat sv'.seq' = uint.nat sv.seq' + 1 := by rw [hsq']; word
      rw [hs1, hcn', hc']
      iframe Hs Hconns Hused
      rw [show uint.nat sv.seq' + 1 + 1 = uint.nat sv.seq' + 2 by omega]
      iframe Hseq
      ipureintro
      exact ⟨rfl, by word, hj1', hj6', by omega⟩
    unfold outRes
    icases Hres with (⟨%out, %Ho, HΨ⟩ | %Ho)
    · ileft
      iexists out
      iframe HΨ
      ipureintro
      rw [Ho]; rfl
    · iright
      ipureintro
      rw [Ho]; rfl
  iintro %Φn HΦn
  (try wp_auto)
  wp_apply (wp_serverConns K.W v K.D) $$ [$Has] as %sl ⟨%ps, Hsl, %Hpl, #Hcs⟩
  · iframe Hd; ipureintro; exact Hbud.2
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  (try wp_auto)
  wp_apply (wp_rnd v.Servers'.len (by rw [hul]; omega)) as %r %Hr
  (try wp_auto)
  wp_alloc sp as Hsp
  (try wp_auto)
  iapply HΦn
  unfold sysTok
  iexists sp, _, 0
  iframe Hsp
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only; word
    · simp only; have : uint.Z r < K.D.ns := by rw [← hul]; exact Hr
      word
    · simp only; word
  isplitr
  · unfold sysConns
    iexists ps
    iframe Hsl Hcs
    ipureintro; exact Hpl
  isplitl [Hseq]
  · simp only
    rw [show uint.nat (0 : w64) + 1 = 1 from rfl]
    iexact Hseq
  iapply budUsed_zero

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
