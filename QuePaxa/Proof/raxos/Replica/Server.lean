/-
Package `replica`: `server.go` (`Server.Run`, `Server.NetworkInit`, `Server.StartProposers`,
`raxos.New`).

Changed against the lab: the proxy's entry points (`NewProxy`, `Proxy.NetworkInit`, `Proxy.Run`)
are premises (`NewProxy.spec`, ...; package `proxy` proves them, `Proxy/`); the recorder's address
is the wildcard `recLis k` and its protocols `netProtos`' `recLisG` (the main tree's `grpcLisAt`,
`Replica/ServeGrpc.lean`); the peers' names come from `strconv.Atoi` (`hyp.AtoiSpec`, proved), their
dials from the main tree's `grpc.Dial` with `WithInsecure` (no error, `recConn_of_dial`);
the batch store's allocation gives its `sync.Map` field's points-to over the deployment's
instances (`StoreInst.lean`) and `isStore_alloc_proof` (`hyp.MapSpecs`).
-/
module

public import QuePaxa.Proof.raxos.Replica.ServeGrpc
public import QuePaxa.Proof.raxos.Proposer.Run
public import QuePaxa.Proof.raxos.Proxy.Store
public import QuePaxa.Proof.raxos.LibDeps

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net EtcdGrove
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src
open quepaxa_dist (hostOf portNat)

/-- A configuration's replicas are the deployment's servers. -/
theorem QConf.n_leS {c : QConf} (h : c.ok) : c.n ≤ nS := Nat.le_of_eq h.n_eq

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]
variable [net.Assumptions] [go.BasicIntoValInj]

attribute [local instance] hyp.qpCodec

variable [gsp : hyp.GrpcSpecs GF] [hr : hyp.RandHyp GF] [ha : hyp.AtoiSpec GF]
variable [QpPrintfDeps GF] [QpNetDeps GF]

-- the generated `sync.Map`/`ClientBatchStore` instances are `sorry` (`StoreInst.lean`)
attribute [-instance] Perennial.raxos.replica.src.ClientBatchStore.ClientBatchStore_typed_pointsto
  Perennial.raxos.replica.src.ClientBatchStore.ClientBatchStore_into_val_typed
  Perennial.raxos.replica.src.ClientBatchStore.ClientBatchStore_access_load_clientBatches
  Perennial.raxos.replica.src.ClientBatchStore.ClientBatchStore_access_store_clientBatches
  Perennial.sync.Map.Map_typed_pointsto Perennial.sync.Map.Map_into_val_typed
  Perennial.internal.sync.HashTrieMap.HashTrieMap_typed_pointsto
  Perennial.internal.sync.HashTrieMap.HashTrieMap_into_val_typed

set_option goose.wp.extras true

theorem Server.Run.wp_proofCore (hRun : Proxy.Run.spec (GF := GF) (hG := hG)) :
    Server.Run.spec (GF := GF) (hG := hG) := by
  intro γ c k s
  wp_start as Hs
  unfold serverProp srvProxy
  icases Hs with ⟨%pr, #Hpr, Hown, #Hsh⟩
  wp_auto
  wp_apply hRun γ c k pr $$ [$Hown $Hsh]
  iapply HΦ; itrivial

/-- Recorder `r`'s address admits gRPC's client preface (`ccDialOk`, `grpc.Dial`'s premise since #81's F1):
it serves the recorder's service (`grpcLisAt_addr`), whose dialers' protocol admits it
(`grpcAddrAt_dialOk`). -/
theorem recLisG_dialOk (γ : QNames) (r : Nat) (hr : 1 ≤ r ∧ r ≤ nS) :
    recLisG (G := hG.goose_globalGS) γ r ⊢ EtcdGrove.ccDialOk (GF := GF) (recAddr r) := by
  obtain ⟨hok, hacc⟩ := recAddr_ok r hr
  iintro #Hl
  iunfold recLisG at Hl
  icases Hl with ⟨%σ, #Hl⟩
  ihave #Ha := EtcdGrove.grpcLisAt_addr (recLis r) (recAddr r) _ hok hacc $$ Hl
  iapply EtcdGrove.grpcAddrAt_dialOk $$ Ha

/-- Recorder `k`'s listener, from the deployment's protocols. -/
theorem netProtos_recLis (γ : QNames) (k : Nat) (hk : 1 ≤ k ∧ k ≤ nS) :
    netProtos (G := hG.goose_globalGS) γ ⊢ recLisG (G := hG.goose_globalGS) γ k := by
  iintro #Hnet
  iunfold netProtos at Hnet
  icases Hnet with ⟨-, -, -, -, Hg⟩
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ (r : Nat) => recLisG (G := hG.goose_globalGS) γ r)
    (i := k - 1) (x := k) (range'_get hk)) $$ Hg

theorem Server.NetworkInit.wp_proofCore [ThreadBoundLe GF (2 ^ 30)] (hNI : Proxy.NetworkInit.spec (GF := GF) (hG := hG)) :
    Server.NetworkInit.spec (GF := GF) (hG := hG) := by
  intro γ c k s
  wp_start as Hs
  unfold serverNew srvProxy srvProposers srvRecorder
  icases Hs with ⟨⟨%pr, #Hpr, Hown, #Hsh⟩, ⟨#Hc, Hpi⟩, ⟨%re, %c0, #Hre, Hconn, #Haddr, #Hrec,
    Hptok⟩⟩
  ihave #Hc' := Hc
  iunfold srvConsts at Hc'
  icases Hc' with ⟨%cv, %toProp, %fromProp, %toFetch, %fromFetch, %toDec, %γ1, %γ2, %γ4, %γ5, %γ6,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hnet, -, %Hk⟩
  have Hk5 : 1 ≤ k ∧ k ≤ nS := ⟨Hk.2.1, Nat.le_trans Hk.2.2 (QConf.n_leS Hk.1)⟩
  wp_auto
  ihave #Hlis := netProtos_recLis γ k Hk5 $$ Hnet
  wp_apply hNI γ c k pr $$ [$Hsh $Hptok]
  wp_apply wp_Recorder_NetworkInitG γ k re c0 $$ [$Hconn $Haddr $Hrec $Hlis]
  iapply HΦ
  unfold serverNet srvProxy srvProposers
  iframe
  iframe #

/-- The peers built so far: `peersP`'s body for the first `ps.length` replicas. -/
def peersAcc (γ : QNames) (ps : List peer) : IProp GF :=
  iprop([∗list] j ↦ p ∈ ps, ⌜sint.Z p.name' = j + 1⌝ ∗
      ∃ (l cc : Loc), ⌜p.client' = interface.mkOk (go.GoType.PointerType consensusClient.ty) #l⌝ ∗
        l ↦□ (consensusClient.mk
          (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #cc)) ∗
        recConn γ (j + 1) cc)

instance peersAcc_persistent (γ : QNames) (ps : List peer) :
    Persistent (peersAcc (GF := GF) γ ps) := by unfold peersAcc; infer_instance

theorem Server.setupgRPC.wp_proof (γ : QNames) (c : QConf) (k : Nat) (s : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ srvConsts γ c k s ∗
      EtcdGrove.http.noProxyEnv (hG := hG) }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"setupgRPC")) (Val #()))
    {{ (peers : GoSlice), RET #peers; ∃ ps, peers ↦* ps ∗ ⌜ps.length = c.n⌝ ∗ peersAcc γ ps }} := by
  wp_start as ⟨#Hc, #Hnpx⟩
  iunfold srvConsts at Hc
  icases Hc with ⟨%cv, %toProp, %fromProp, %toFetch, %fromFetch, %toDec, %γ1, %γ2, %γ4, %γ5, %γ6,
    -, #Hcfg, #Hcv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcons, #Hsmr, #Hnet,
    -, %Hk⟩
  have Hn5 := QConf.n_leS Hk.1
  iunfold cfgVal at Hcv
  icases Hcv with ⟨#Hpeers, -⟩
  ihave %Hplen := ownSlice_len $$ Hpeers
  rw [peersCfg_length, ← Hk.1.n_eq] at Hplen
  wp_auto
  wp_apply (wp_slice_make2 (V := peer) _) as %sl ⟨Hsl, Hcap⟩
  · ipureintro; word
  iStructNamedPrefix Hcfg "C"
  wp_auto
  ihave HI : (∃ (i : w64) (psl : GoSlice) (ps : List peer)
      (pv : raxos.configuration.ReplicaInstance),
      "i" ∷ i_ptr ↦ i ∗ "peeri" ∷ peeri_ptr ↦ pv ∗ "peers" ∷ peers_ptr ↦ psl ∗
      "Hsl" ∷ psl ↦* ps ∗ "Hcap" ∷ ownSliceCap peer psl (DFrac.own 1) ∗
      "#Hacc" ∷ peersAcc γ ps ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ c.n ∧ ps.length = sint.nat i⌝ : IProp GF)
      $$ [i peeri peers Hsl Hcap]
  · iexists _, _, [], _
    rw [show List.replicate 0 (zero_val peer) = ([] : List peer) from rfl]
    iframe
    isplitl []
    · unfold peersAcc; iapply BigSepL.bigSepL_nil.2; iempintro
    · ipureintro; simp; word
  wp_for HI
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z cv.Peers'.len := ⟨Hi.1, by simpa [goose_wp_simp_extra] using Hif⟩
    have Hj : sint.nat i < c.n := by word
    have Hj' : sint.nat i < peersCfg.length := by rw [peersCfg_length, ← Hk.1.n_eq]; exact Hj
    list_elem peersCfg (sint.nat i) as pc
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z i) peersCfg _ pc Hi.1 $$ [] as -
    · iframe #; ipureintro; exact Hpc_lookup
    have Hk' : 1 ≤ sint.nat i + 1 ∧ sint.nat i + 1 ≤ nS :=
      ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (Nat.lt_of_lt_of_le Hj Hn5)⟩
    have Hpc : pc = ⟨decStr (sint.nat i + 1), hostOf (proxyAddr (sint.nat i + 1)),
        fmt.decimalNat (portNat (proxyAddr (sint.nat i + 1))),
        fmt.decimalNat (portNat (recAddr (sint.nat i + 1)))⟩ := by
      rw [peersCfg_get _ (by omega)] at Hpc_lookup; exact (Option.some.inj Hpc_lookup).symm
    subst Hpc
    dsimp only
    rw [recAddr_peer Hk']
    ihave #Hgp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
    · iPkgInit
    wp_apply gsp.WithInsecure as %o #Ho
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType
      google_golang_org.grpc.DialOption.ty)))) (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := GoInterface)
      (t := google_golang_org.grpc.DialOption.ty) [o]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %ol ⟨Hol, -⟩
    rw [show go.arrayLiteralSize [KeyedElement none
      (ElementExpression google_golang_org.grpc.DialOption.ty #o)] = 1 from rfl]
    imod ownSlice_persist _ _ _ $$ Hol with #Hol
    ihave #Hdo : dialOptsAt (GF := GF) (slice.mk ol (W64 1) (W64 1)) [GrpcDialOpt.insecure] $$ []
    · unfold dialOptsAt
      iexists [o]
      iframe #
      try (iapply BigSepL2.bigSepL2_cons.2; iframe #)
      iapply BigSepL2.bigSepL2_nil.2
      iempintro
    ihave #Hlis := netProtos_recLis γ (sint.nat i + 1) Hk' $$ Hnet
    ihave #Hdk := recLisG_dialOk γ (sint.nat i + 1) Hk' $$ Hlis
    ihave #Hdirg : EtcdGrove.grpcDialDirect (GF := GF) [GrpcDialOpt.insecure] (recAddr (sint.nat i + 1)) $$ []
    · iunfold EtcdGrove.grpcDialDirect
      iright; iright; iexact Hnpx
    ihave #Htracing : EtcdGrove.tracingOff (GF := GF) $$ []
    · iapply raxos.replica.src.tracingOff_of_init; iPkgInit
    wp_apply gsp.Dial (recAddr (sint.nat i + 1)) (slice.mk ol (W64 1) (W64 1)) [GrpcDialOpt.insecure] anyRes
      as %cc %err ⟨%He, #Hcc0, -, -⟩
    · iframe #
      ipureintro
      obtain ⟨h1, h2, h3, h4⟩ := insecure_dialOk
      exact ⟨h1, h2, h3, h4, (recAddr_dialOk _ Hk').1, (recAddr_dialOk _ Hk').2⟩
    ihave #Hcc := recConn_of_dial γ (sint.nat i + 1) Hk' cc $$ [$Hcc0 $Hlis]
    rw [He]
    wp_auto
    have Hds := decStr_small (sint.nat i + 1) ⟨Hk'.1, Nat.le_trans Hk'.2 nS_le⟩
    wp_apply ha.Atoi (decStr (sint.nat i + 1)) Hds.1
    rw [Hds.2]
    wp_func_call
    wp_call
    wp_auto
    wp_alloc lcl as Hlcl
    ipersist Hlcl
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType peer.ty))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := peer) (t := peer.ty) [_]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_apply wp_slice_append (V := peer) _ _ _ _ _ $$ [$Hsl $Hcap $Hl1] as %psl' ⟨Hsl, Hcap, -⟩
    wp_for_post
    iframe
    iexists _, psl', _, _
    iframe
    isplitl []
    · unfold peersAcc
      iapply (BigSepL.bigSepL_snoc (Φ := fun j (p : peer) => iprop(⌜sint.Z p.name' = j + 1⌝ ∗
        ∃ (l cc : Loc), ⌜p.client' = interface.mkOk (go.GoType.PointerType consensusClient.ty) #l⌝ ∗
          l ↦□ (consensusClient.mk
            (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #cc)) ∗
          recConn γ (j + 1) cc))).2
      iframe #
      isplitr
      · ipureintro; dsimp only; rw [Hi.2.2]; word
      isplitr
      · ipureintro; rfl
      rw [Hi.2.2]; iexact Hcc
    · ipureintro; simp only [List.length_append, List.length_singleton]; refine ⟨by word, by word, by word⟩
  · iapply HΦ
    iexists ps; iframe; iframe #
    ipureintro; rw [Hi.2.2]; word

theorem Server.createProposers.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (γ : QNames) (c : QConf) (k : Nat) (s : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ srvProposers γ c k s ∗
      EtcdGrove.http.noProxyEnv (hG := hG) }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"createProposers")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hs, #Hnpx⟩
  unfold srvProposers
  icases Hs with ⟨#Hc, Hpi⟩
  wp_auto
  wp_apply Server.setupgRPC.wp_proof γ c k s $$ [$Hc $Hnpx] as %peers ⟨%pls, Hpl, %Hpll, #Hacc⟩
  ipersist Hpl
  ihave #Hpeers : peersP γ c.n peers $$ []
  · unfold peersP; iexists pls; iframe #
    isplitr
    · ipureintro; exact Hpll
    iunfold peersAcc at Hacc; iexact Hacc
  iunfold srvConsts at Hc
  icases Hc with ⟨%cv, %toProp, %fromProp, %toFetch, %fromFetch, %toDec, %γ1, %γ2, %γ4, %γ5, %γ6,
    #Hname, -, -, #Hnum, #HtoP, #HbtoP, #HfromP, #HbfromP, #HtoF, #HbtoF, #HfromF, #HbfromF,
    #HtoD, #HbtoD, #HdebugOn, #HdebugLevel, #HserverMode, #HisAsync, #HasyncTimeOut,
    #HtimeEpochSize, #Hcons, #Hsmr, -, #Hconf, %Hk⟩
  have Hp5 : c.pipe ≤ 5 := by have := Hk.1.valid; unfold QConf.valid at this; omega
  icases Hpi with ⟨%psl, Hpis, Hpsl, Hpcap⟩
  ihave HI : (∃ (i : w64) (psl : GoSlice) (ps : List Loc), "i" ∷ i_ptr ↦ i ∗
      "Hpis" ∷ s.[Server, go!"ProposerInstances"] ↦ psl ∗ "Hpsl" ∷ psl ↦* ps ∗
      "Hpcap" ∷ ownSliceCap Loc psl (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ c.pipe + 8 ∧ ps.length = sint.nat i⌝ : IProp GF)
      $$ [i Hpis Hpsl Hpcap]
  · iexists _, _, _; iframe; ipureintro; simp; word
  wp_for HI
  wp_if_destruct
  · have hNP := prop.NewProposer.wp_proof (GF := GF) (hG := hG) γ c k i peers toProp fromProp toFetch
      fromFetch toDec γ1 γ2 γ4 γ5 γ6
    simp only [callV, List.foldl_cons, List.foldl_nil] at hNP
    wp_apply hNP $$ [$HbtoP $HbfromP $HbtoF $HbfromF $HbtoD $Hcons $Hsmr $Hpeers $Hconf]
      as %p Hp
    · ipureintro; exact Hk
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType
      (go.GoType.PointerType Proposer.ty))))) (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := Loc) (t := go.GoType.PointerType Proposer.ty) [p]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hpsl $Hpcap $Hl1] as %psl' ⟨Hpsl, Hpcap, -⟩
    ihave %Hlen := ownSlice_len $$ Hpsl
    have Hb : 0 ≤ sint.Z (psl'.len - W64 1) ∧ sint.Z (psl'.len - W64 1) < sint.Z psl'.len := by
      simp only [List.length_append, List.length_singleton] at Hlen; constructor <;> word
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index psl' _ (ps ++ [p]) _ p Hb.1 $$ [Hpsl] as Hpsl
    · iframe; ipureintro
      simp only [List.length_append, List.length_singleton] at Hlen
      have : (sint.Z (psl'.len - W64 1)).toNat = ps.length := by word
      rw [this]; simp
    wp_apply prop.Proposer.runProposer.wp_proof γ c k p $$ [$Hp]
    wp_for_post
    iframe
    iexists _, psl', _
    iframe
    ipureintro; simp only [List.length_append, List.length_singleton]; word
  · iapply HΦ; itrivial

theorem Server.StartProposers.wp_proofCore [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    Server.StartProposers.spec (GF := GF) (hG := hG) := by
  intro γ c k s
  wp_start as ⟨Hs, #Hnpx⟩
  unfold serverNet
  icases Hs with ⟨Hpx, Hps⟩
  wp_auto
  wp_apply Server.createProposers.wp_proof γ c k s $$ [$Hps $Hnpx]
  iapply HΦ
  unfold serverProp; iframe

theorem NewRecorder.wp_proof (γ : QNames) (c : QConf) (k : Nat)
    (cv : raxos.configuration.InstanceConfig) (cb : Loc) (γs : GName) (ch : Loc) (γc : ChanNames)
    (hk : c.ok ∧ 1 ≤ k ∧ k ≤ c.n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ cfgVal cv ∗ isStore γ γs cb ∗
        isChanBag γc ch (decisionP γ) ∗ recHalf γ k ∅ ∗ inv consN (consInv γ) }}
      (callV (@! raxos.replica.src.NewRecorder) [ #cv, #cb, #ch, #(W64 k), #false, #(W64 0)])
    {{ (re : Loc), RET #re; re.[Recorder, go!"connection"] ↦ null ∗
        re.[Recorder, go!"address"] ↦□ recLis k ∗
        isRecorder γ k re }} := by
  simp only [callV, List.foldl_cons, List.foldl_nil]
  wp_start as ⟨Hcv, #Hst, #Hch, Hhalf, #Hinv⟩
  unfold cfgVal
  icases Hcv with ⟨#Hpeers, #Hclients⟩
  wp_auto
  wp_apply (wp_slice_make2 (V := RecorderSlot) _) as %sl ⟨Hsl, Hcap⟩
  · ipureintro; word
  irename «$v9» => Hmu
  generalize «$v9_ptr» = mu at *
  rename_i re_ptr
  ihave %Hplen := ownSlice_len $$ Hpeers
  rw [peersCfg_length, ← hk.1.n_eq] at Hplen
  have Hn5 := QConf.n_leS hk.1
  iapply wp_fupd
  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i + 1 ≤ k⌝ : IProp GF)
    $$ [i]
  · iexists _; iframe; ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z cv.Peers'.len := ⟨Hi.1, by word⟩
    have Hj : sint.nat i < c.n := by word
    have Hj' : sint.nat i < peersCfg.length := by rw [peersCfg_length, ← hk.1.n_eq]; exact Hj
    list_elem peersCfg (sint.nat i) as pc
    have Hk' : 1 ≤ sint.nat i + 1 ∧ sint.nat i + 1 ≤ nS :=
      ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (Nat.lt_of_lt_of_le Hj Hn5)⟩
    have Hpc : pc = ⟨decStr (sint.nat i + 1), hostOf (proxyAddr (sint.nat i + 1)),
        fmt.decimalNat (portNat (proxyAddr (sint.nat i + 1))),
        fmt.decimalNat (portNat (recAddr (sint.nat i + 1)))⟩ := by
      rw [peersCfg_get _ (by omega)] at Hpc_lookup; exact (Option.some.inj Hpc_lookup).symm
    subst Hpc
    simp only [Hb, _root_.and_self, ↓reduceIte]
    icases ownSlice_elem_acc (sint.Z i) _ cv.Peers' _ peersCfg Hi.1 Hpc_lookup $$ Hpeers
      with ⟨#He, -⟩
    iStructNamedPrefix He "E"
    wp_auto
    have Hds := decStr_small (sint.nat i + 1) ⟨Hk'.1, Nat.le_trans Hk'.2 nS_le⟩
    wp_apply ha.Atoi (decStr (sint.nat i + 1)) Hds.1
    rw [Hds.2]
    wp_if_destruct
    · simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_for_post
      iStructNamed re
      ipersist address
      ipersist clientBatches
      ipersist recorderToProxyChan
      ipersist name
      ipersist instanceMutex
      imod sync.init_Mutex (recInv γ k re_ptr) ⊤ mu $$ Hmu [slots Hsl Hcap Hhalf] with #Hmux
      · inext
        unfold recInv
        iexists sl, [], ∅
        rw [show List.replicate 0 (zero_val RecorderSlot) = ([] : List RecorderSlot) from rfl]
        iframe
        isplitl []
        · imodintro; iintro %j %s0 %Hj; simp at Hj
        · ipureintro; intro i _; rfl
      imodintro
      iapply HΦ
      iframe
      have Hkk : sint.nat i + 1 = k := by word
      rw [Hkk]
      rw [show recLis k = go!"0.0.0.0:" ++ fmt.decimalNat (portNat (recAddr k)) from rfl]
      iframe #
      unfold isRecorder
      iexists cb, γs, ch, γc, mu
      iframe #
      ipureintro; omega
    · wp_for_post
      iframe
      iexists _; iframe; ipureintro
      have : k ≠ sint.nat i + 1 := by intro h; apply Hif; rw [h]
      constructor <;> word
  · exfalso; word

/-- A new bag channel of capacity `10000`. -/
theorem wp_make_bag {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V]
    {t : go.GoType} [IntoValTyped (GF := GF) V t] (P : V → IProp GF) :
    {{ (True : IProp GF) }}
      (App (Val #(functions go.make2 [go.GoType.ChannelType go.ChanDir.sendrecv t]))
        (Val #(W64 10000)))
    {{ (ch : Loc), RET #ch; ∃ γc, isChanBag γc ch P }} := by
  iintro %Φ - HΦ
  iapply wp_fupd
  wp_apply (chan.wp_make2 (V := V) (W64 10000)) as %ch %γc ⟨#Hch, -, Hoc⟩
  · ipureintro; word
  imod start_bag P _ ch γc (by simp) $$ Hch Hoc with #Hbag
  imodintro
  iapply HΦ
  iexists γc; iexact Hbag

theorem New.wp_proofCore [hMV : hyp.MapSpecs GF] (hNP : NewProxy.spec (GF := GF) (hG := hG)) :
    New.spec (GF := GF) (hG := hG) := by
  intro γ c k cfg cv logPath
  simp only [callV, List.foldl_cons, List.foldl_nil]
  wp_start as ⟨#Hcfg, Hcv, Hres⟩
  ihave #Hcv' : cfgVal cv $$ [Hcv]
  · iexact Hcv
  unfold replicaRes
  icases Hres with ⟨%Hk, #Hconf, Hptok, Hhalf, Hfront, #Hcons, #Hsmr, #Hnet, #Hnil, #Hspent⟩
  wp_auto
  wp_apply (wp_make_bag (V := ProposeRequest) (proposeReqP γ k)) as %toProp ⟨%γ1, #Hb1⟩
  wp_apply (wp_make_bag (V := ProposeResponse) (proposeRespP γ k)) as %fromProp ⟨%γ2, #Hb2⟩
  wp_apply (wp_make_bag (V := Decision) (decisionP γ)) as %fromRec ⟨%γ3, #Hb3⟩
  wp_apply (wp_make_bag (V := FetchRequest) fetchReqP) as %toFetch ⟨%γ4, #Hb4⟩
  wp_apply (wp_make_bag (V := FetchResposne) (fetchRespP γ)) as %fromFetch ⟨%γ5, #Hb5⟩
  wp_apply (wp_make_bag (V := Decision) (decisionP γ)) as %toDec ⟨%γ6, #Hb6⟩
  irename «$v11» => Hcb
  generalize «$v11_ptr» = cb at *
  iStructNamed Hcb
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.raxos.replica.src $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, -, -, #Hsync, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ clientBatches
  imod isStore_alloc_proof γ cb ⊤ Hnn $$ Hsync clientBatches with ⟨%γs, #Hst⟩
  have hNP' := hNP γ c k cv toProp fromProp fromRec toFetch
    fromFetch toDec γ1 γ2 γ3 γ4 γ5 γ6 sr_ptr cb γs logPath
  simp only [callV, List.foldl_cons, List.foldl_nil] at hNP'
  wp_apply hNP' $$ [$Hcv' $Hb1 $Hb2 $Hb3 $Hb4 $Hb5 $Hb6 $Hst $Hfront $Hcons $Hsmr $Hnet
    $Hnil $Hspent $Hconf] as %pr ⟨Hown, #Hsh⟩
  · ipureintro; exact Hk
  have hNR := NewRecorder.wp_proof (GF := GF) (hG := hG) γ c k cv cb γs fromRec γ3 Hk
  simp only [callV, List.foldl_cons, List.foldl_nil] at hNR
  wp_apply hNR $$ [$Hcv' $Hst $Hb3 $Hhalf $Hcons] as %re ⟨Hconn, #Haddr, #Hrec⟩
  iapply wp_fupd
  wp_apply QpPrintfDeps.printf _ slice.nil [] (DFrac.own 1) as %n %e -
  · iframe #
    isplitl []
    · iapply ownSlice_nil
    · iunfold fmt.argsOk; ileft; ipureintro; simp [fmt.ArgsWf]
  iStructNamed sr
  rw [show (W64 c.pipe + W64 1 + W64 3 : w64) = W64 ((c.pipe : Int) + 4) by
    have := Hk.1.valid; unfold QConf.valid at this; word]
  ipersist name; ipersist ProxyInstance; ipersist RecorderInstance; ipersist proxyToProposerChan
  ipersist proposerToProxyChan; ipersist proxyToProposerFetchChan; ipersist proposerToProxyFetchChan
  ipersist cfg; ipersist numProposers; ipersist serverMode; ipersist debugOn; ipersist debugLevel
  ipersist proxyToProposerDecisionChan; ipersist isAsync; ipersist asyncTimeOut
  ipersist timeEpochSize
  imodintro
  iapply HΦ
  unfold serverNew srvProxy srvProposers srvConsts srvRecorder
  isplitl [Hown]
  · iexists pr; iframe; iframe #
  isplitl [ProposerInstances]
  · isplitl []
    · iexists cv, toProp, fromProp, toFetch, fromFetch, toDec, γ1, γ2, γ4, γ5, γ6
      iframe #
      ipureintro; exact Hk
    · iexists slice.nil; iframe
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
  · iexists re, null
    iframe
    iframe #
  done

end proof

end Perennial.raxos
