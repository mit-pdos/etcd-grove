/-
`Client(d, c)` (`quepaxanet.go`) on the well-formed deployment, client machine `c`'s program:
`WellFormed(d)` (true) and the index check, then `runClient(d, c, false)`: its QuePaxa client (`newClient`, once,
before serving), then `remote.ServeClient` whose `newClient` returns that client (`tok sys`: the
client's `*Sys`, whose facts `isSysL` are persistent) and whose `op` is `Op` (`wp_Op`, as remote's
`opMaybe`: overlapping calls are fine, `KitSys.lean`). The callees' specs are parameters (remote's
`ServeClient`, the kit's `Codec`, `net`'s, `io.ReadFull`'s, `bufio.NewReader`'s, `time.After`'s);
the kit's `Linked.lean` supplies the proofs.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.NewClient
public import QuePaxa.Spec.raxos.examples.quepaxanet.WellFormed
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

variable [Perennial.raxos.QpCfg]

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace raxos.examples.quepaxanet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open raxos raxos.pure raxos.msg

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem' : raxos.examples.quepaxanet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [net.Assumptions] [go.BasicIntoValInj] [_root_.Perennial.bufio.Assumptions]
variable [_root_.Perennial.io.Assumptions] [time.Assumptions]
variable [raxos.proto.client.Assumptions] [raxos.replica.src.Assumptions] [ps : hyp.PbSpecs GF]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [QpBufioDeps GF]

attribute [local instance] HeapGS.goose_globalGS

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

theorem Client.wp_proof
    (wp_WellFormed : raxos.examples.quepaxanet.WellFormed.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := QIn) (O := QOut))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_Accept : net.Listener.Accept.spec (GF := GF) (hG := hG))
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_ReadFull : raxos.ioLt.ReadFull.spec (GF := GF) (hG := hG))
    (wp_Dial : net.Dial.spec (GF := GF) (hG := hG))
    (wp_NewReader : EtcdGrove.bufio.NewReader.specOk (GF := GF) (hG := hG))
    (wp_After : time.After.spec (GF := GF) (hG := hG)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro γ v c hc
  have hlt := nC_lt
  have hnC32 : nC < 2 ^ 32 := by omega
  obtain ⟨cn, hcn⟩ : ∃ cn : Nat, uint.nat c = cn := ⟨_, rfl⟩
  have hcw : c = W64 (cn : Int) := by subst hcn; word
  subst hcw
  rw [hcn] at hc ⊢
  obtain ⟨me, hme, -, -, hmeS⟩ := client_get hc
  wp_start as ⟨#Hd, Hres, #Hra, #Hmap⟩
  ihave %Hlen := quepaxa_dist.deployRepr_lens v QpCfg.cfgD $$ Hd
  have hncv : v.Clients'.len = W64 (nC : Int) := len_eq_w64 nC _ Hlen.2.2.1 Hlen.2.2.2 hnC32
  obtain ⟨hc0, hc1, hc2⟩ := slice_idx cn nC _ Hlen.2.2.1 Hlen.2.2.2 hc hnC32
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WellFormed v QpCfg.cfgD $$ []
  · iframe #
  rw [decide_eq_true QpCfg.cfgWF]
  wp_auto
  rw [hncv]
  have hnle : ¬ uint.Z (W64 (nC : Int)) ≤ uint.Z (W64 (cn : Int)) := by
    have := hc; word
  wp_if_destruct
  · exact absurd (by first | exact Hif | exact of_decide_eq_true (go.IntoValInj.intoVal_inj (V := Bool) Hif)) hnle
  try wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply newClient.wp_proof wp_Listen wp_Accept wp_Read wp_Write wp_Close wp_ReadFull wp_Dial
    wp_NewReader γ v cn hc $$ [Hres] as %s #Hsys
  · iframe Hres Hd
  ipersist s
  try wp_auto
  simp only [hc0, hc1, _root_.and_self, ↓reduceIte]
  iunfold quepaxa_dist.deployRepr at Hd
  icases Hd with ⟨#Hsv, #Hcv⟩
  wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (cn : Int)))
    (QpCfg.cfgD.clients.map quepaxa_dist.ClientAddrs.val) DFrac.discard me.val hc0) $$ [] as -
  · iframe #; ipureintro
    rw [hc2, List.getElem?_map, hme]; rfl
  try wp_auto
  rw [← hmeS]
  wp_apply (wp_Codec γ) as %cd #Hcd
  wp_apply attempt.wp_proof as %d -
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (qR γ)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = interface.mkOk (go.GoType.PointerType
      raxos.examples.quepaxanet.Sys.ty) #s⌝)) $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · -- the operation: `Op` over the client
    iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Φo
    iintro !> %Φr ⟨%Hsys', HL, -⟩ HΦr
    subst Hsys'
    wp_auto
    wp_apply Op.wp_proof wp_Dial wp_Write wp_Close wp_After γ cn s i Φo $$ [HL] as %v Hv
    · iframe HL Hsys
    iapply HΦr
    isplitr
    · ipureintro; rfl
    icases Hv with (⟨%o, %Ho, HΦ⟩ | %Ho)
    · subst Ho
      ileft
      iexists o
      iframe HΦ
      ipureintro; rfl
    · subst Ho
      iright
      ipureintro; rfl
  · -- the client's system
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    ipureintro; rfl

end proof

end raxos.examples.quepaxanet
end Perennial
