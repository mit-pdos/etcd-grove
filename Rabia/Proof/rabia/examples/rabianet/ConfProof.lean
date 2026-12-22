/-
(Ported from dsverify-lab `examples/rabia/proof/Proof/rabia/examples/rabianet/{Configure,SendConf,
AwaitConf,New}.lean`, run `rabia-r1wake-1`, onto our driver's Go and `Net/`.)

The driver's configuration protocol (`rabianet.go`), over the well-formed deployment (`RbCfg`):
`batchSize`, `batchMs`, `blocks`, `configure(peers, conf, nc)` (from `Conf`'s points-to),
`choose(ns)` (`math/rand.Intn`: any value), `encode`, `decode(b, ns)`, `String`, `sendConf` (dial,
write the five bytes, read the acknowledgment, close), `netAddrs(d)`, `serveAddrs(d)`,
`Configure(d, conf)` (to every client machine, then every server, each until it acknowledges),
`awaitConf` (listen, retrying; accept and answer every configuration it reads), `waitConf`.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.Specs
public import Rabia.Proof.rabia.examples.rabianet.Digits
public import Net.Proof.net.AtAddr
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.wire.Pkg
public import Perennial.Proof.time
public import Perennial.Proof.sync.Base
public import Proof.math.rand.IntnPos

@[expose] public section

variable [Perennial.rabia.RbCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode model Net rabia.internal.message
  rabia.internal.config rabia.internal.tcp rabia

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]

def confPre (cf : RCfg) (ps : GoSlice) : Config :=
  { Role' := go!"svr", Id' := (zeroValDef : Config).Id', ControllerAddr' := (zeroValDef : Config).ControllerAddr',
    ProjectFolder' := go!"/tmp/rabia-net",
    LogLevel' := go!"warn", SvrIp' := (zeroValDef : Config).SvrIp', ProxyPort' := (zeroValDef : Config).ProxyPort',
    NetworkPort' := (zeroValDef : Config).NetworkPort', Peers' := ps,
    ProxyAddr' := (zeroValDef : Config).ProxyAddr', ClosedLoop' := true, NServers' := W64 cf.n,
    NFaulty' := W64 cf.f,
    NClients' := W64 nC, NConcurrency' := W64 1, NClientRequests' := W64 8,
    ClientThinkTime' := W64 0, ClientBatchSize' := W64 1, ProxyBatchSize' := W64 cf.batchSize,
    ProxyBatchTimeout' := W64 cf.batchMs * W64 1000000, NetworkBatchSize' := W64 0,
    NetworkBatchTimeout' := W64 0, NMinusF' := (zeroValDef : Config).NMinusF', Majority' := (zeroValDef : Config).Majority',
    MajorityPlusF' := (zeroValDef : Config).MajorityPlusF', FaultyPlusOne' := (zeroValDef : Config).FaultyPlusOne',
    LenLedger' := (zeroValDef : Config).LenLedger',
    LenBlockArray' := (zeroValDef : Config).LenBlockArray', LenChannel' := (zeroValDef : Config).LenChannel',
    LenPQueue' := (zeroValDef : Config).LenPQueue',
    IoBufSize' := (zeroValDef : Config).IoBufSize', TcpBufSize' := (zeroValDef : Config).TcpBufSize', KeyLen' := (zeroValDef : Config).KeyLen',
    ValLen' := (zeroValDef : Config).ValLen', SvrLogInterval' := (zeroValDef : Config).SvrLogInterval',
    ClientLogInterval' := (zeroValDef : Config).ClientLogInterval', ClientTimeout' := W64 0,
    ConsensusStartAfter' := (zeroValDef : Config).ConsensusStartAfter', StorageMode' := (zeroValDef : Config).StorageMode',
    RedisAddr' := (zeroValDef : Config).RedisAddr' }

set_option goose.wp.extras true in
/-- `batchSize(i)`. -/
theorem batchSize.wp_proof (cf : RCfg) (hi : cf.batch < 4) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
      (App (Val (@! rabia.examples.rabianet.batchSize)) (Val #(W64 cf.batch)))
    {{ RET #(W64 cf.batchSize); True }} := by
  wp_start
  wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.uint64)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w64) (t := go.uint64) [W64 1, W64 2, W64 3, W64 10]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hiz : sint.Z (W64 cf.batch) = cf.batch := by word
  obtain ⟨h1, h2⟩ := Hlen
  simp only [List.length_cons, List.length_nil] at h1 h2
  rw [ite_eq_left (by rw [hiz]; constructor <;> word)]
  wp_apply wp_load_slice_index _ _ _ _ (W64 cf.batchSize) (by word) $$ [$Hsl] as -
  · ipureintro; rw [hiz, Int.toNat_natCast]
    unfold RCfg.batchSize
    generalize cf.batch = i at hi ⊢
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  iapply HΦ; itrivial

set_option goose.wp.extras true in
/-- `batchMs(i)`. -/
theorem batchMs.wp_proof (cf : RCfg) (hi : cf.bms < 5) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
      (App (Val (@! rabia.examples.rabianet.batchMs)) (Val #(W64 cf.bms)))
    {{ RET #(W64 cf.batchMs); True }} := by
  wp_start
  wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.uint64)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w64) (t := go.uint64) [W64 1, W64 2, W64 5, W64 10, W64 50]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hiz : sint.Z (W64 cf.bms) = cf.bms := by word
  obtain ⟨h1, h2⟩ := Hlen
  simp only [List.length_cons, List.length_nil] at h1 h2
  rw [ite_eq_left (by rw [hiz]; constructor <;> word)]
  wp_apply wp_load_slice_index _ _ _ _ (W64 cf.batchMs) (by word) $$ [$Hsl] as -
  · ipureintro; rw [hiz, Int.toNat_natCast]
    unfold RCfg.batchMs
    generalize cf.bms = i at hi ⊢
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  iapply HΦ; itrivial

set_option goose.wp.extras true in
/-- `blocks(i)`. -/
theorem blocks.wp_proof (cf : RCfg) (hi : cf.blocks < 4) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
      (App (Val (@! rabia.examples.rabianet.blocks)) (Val #(W64 cf.blocks)))
    {{ RET #(W64 cf.blockLen); True }} := by
  wp_start
  wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.uint64)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w64) (t := go.uint64) [W64 2, W64 3, W64 5, W64 10]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hiz : sint.Z (W64 cf.blocks) = cf.blocks := by word
  obtain ⟨h1, h2⟩ := Hlen
  simp only [List.length_cons, List.length_nil] at h1 h2
  rw [ite_eq_left (by rw [hiz]; constructor <;> word)]
  wp_apply wp_load_slice_index _ _ _ _ (W64 cf.blockLen) (by word) $$ [$Hsl] as -
  · ipureintro; rw [hiz, Int.toNat_natCast]
    unfold RCfg.blockLen
    generalize cf.blocks = i at hi ⊢
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  iapply HΦ; itrivial

/-- A non-negative word's signed half. -/
theorem sdiv2_eq (n : Nat) (h : n < 2 ^ 63) : (W64 (n : Int)).sdiv (W64 2) = W64 ((n / 2 : Nat) : Int) := by
  have h1 : (W64 (n : Int)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  have h2 : (W64 2).msb = false := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.sdiv_eq, h1, h2]
  simp; omega

/-- `CalcConstants`' fields at a configuration `choose` can pick, then `LenBlockArray`. -/
theorem confVal_eq (cf : RCfg) (hc : cf.Ok) (ps : GoSlice) :
    { confPre cf ps with
      NMinusF' := (confPre cf ps).NServers' - (confPre cf ps).NFaulty',
      Majority' := (confPre cf ps).NServers'.sdiv (W64 2) + W64 1,
      MajorityPlusF' := (confPre cf ps).NServers'.sdiv (W64 2) + (confPre cf ps).NFaulty' + W64 1,
      FaultyPlusOne' := (confPre cf ps).NFaulty' + W64 1,
      NClientRequests' := if (confPre cf ps).NClientRequests' = W64 0 then W64 10000000
        else (confPre cf ps).NClientRequests',
      LenLedger' := W32 10000, LenBlockArray' := W64 cf.blockLen, LenChannel' := W64 500000,
      IoBufSize' := W64 16384000, TcpBufSize' := W64 7000000, KeyLen' := W64 8,
      ValLen' := W64 8, SvrLogInterval' := W64 4000000000,
      ClientLogInterval' := W64 15000000000, ConsensusStartAfter' := W64 0,
      StorageMode' := W64 0 } = confVal cf ps := by
  have hnb := hc.n_bounds
  obtain ⟨n, f, ba, bm, bl⟩ := cf
  simp only [RCfg.Ok] at hc
  obtain ⟨⟨-, hf⟩, -, hbm, -⟩ := hc
  simp only at hnb hf
  have hms : W64 (([1, 2, 5, 10, 50] : List Nat).getD bm 0 : Nat) * W64 1000000 =
      W64 ((([1, 2, 5, 10, 50] : List Nat).getD bm 0) * 1000000 : Nat) := by
    rcases (show bm = 0 ∨ bm = 1 ∨ bm = 2 ∨ bm = 3 ∨ bm = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hsd : (W64 (n : Int)).sdiv (W64 2) = W64 ((n / 2 : Nat) : Int) := sdiv2_eq n (by omega)
  simp only [confPre, confVal, RCfg.q, RCfg.maj, RCfg.mpf, RCfg.fp1, RCfg.batchMs, hms, hsd]
  have e1 : W64 (n : Int) - W64 (f : Int) = W64 ((n - f : Nat) : Int) := by word
  have e2 : W64 ((n / 2 : Nat) : Int) + W64 1 = W64 ((n / 2 + 1 : Nat) : Int) := by word
  have e3 : W64 ((n / 2 : Nat) : Int) + W64 (f : Int) + W64 1 = W64 ((n / 2 + f + 1 : Nat) : Int) := by
    word
  have e4 : W64 (f : Int) + W64 1 = W64 ((f + 1 : Nat) : Int) := by word
  rw [e1, e2, e3, e4]
  rfl

set_option goose.wp.extras true in
theorem configure.wp_proofCore (D : ConfNetDeps (GF := GF)) (ps : GoSlice) (cf : RCfg) (hc : cf.Ok) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
        (globalAddr rabia.internal.config.Conf ↦ (zeroValDef : rabia.internal.config.Config)) }}
      (App (App (App (Val (@! rabia.examples.rabianet.configure)) (Val #ps)) (Val #(confV cf)))
        (Val #(W64 nC)))
    {{ RET #(); globalAddr rabia.internal.config.Conf ↦ confVal cf ps }} := by
  wp_start as Hc
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hc
  iStructNamed Hc
  rw [show rabia.examples.rabianet.ProjectFolder = #(go!"/tmp/rabia-net") from rfl]
  wp_auto
  wp_apply batchSize.wp_proof cf hc.2.1
  wp_apply batchMs.wp_proof cf hc.2.2.1
  ihave Hc : globalAddr rabia.internal.config.Conf ↦ confPre cf ps $$ [-HΦ c conf]
  · iapply typedPointsto_combine _ _ _ Hnn
    dsimp only [TypedPointsto.typedPointstoDef, rabia.internal.config.Config.Config_typed_pointsto,
      confPre]
    iFrameNamed
  wp_apply D.calcConstants (globalAddr rabia.internal.config.Conf) (confPre cf ps) $$ [Hc] as Hc
  · iexact Hc
  wp_apply blocks.wp_proof cf hc.2.2.2
  iStructNamed Hc
  iapply HΦ
  rw [← confVal_eq cf hc ps]
  iapply typedPointsto_combine _ _ _ Hnn
  dsimp only [TypedPointsto.typedPointstoDef, rabia.internal.config.Config.Config_typed_pointsto,
    confPre]
  iFrameNamed
  iExactEq NClientRequests
  rfl

set_option goose.wp.extras true in
/-- `choose(ns)` (`choose.spec`). -/
theorem choose.wp_proof : choose.spec (GF := GF) := by
  wp_start
  have hm1 := maxS_pos
  have hm2 := maxS_le
  wp_auto
  have hpos : 0 < sint.Z ((W64 (maxS : Int) - W64 1) / W64 2 + W64 1) := by word
  wp_apply (_root_.Perennial.math.rand.wp_Intn_pos (GF := GF)) _ hpos as %s %Hs
  wp_apply (_root_.Perennial.math.rand.wp_Intn_pos (GF := GF)) (W64 4) (by decide) as %a %Ha
  wp_apply (_root_.Perennial.math.rand.wp_Intn_pos (GF := GF)) (W64 5) (by decide) as %b %Hb
  wp_apply (_root_.Perennial.math.rand.wp_Intn_pos (GF := GF)) (W64 4) (by decide) as %c %Hc
  rw [show sint.Z (W64 4) = 4 from rfl] at Ha Hc
  rw [show sint.Z (W64 5) = 5 from rfl] at Hb
  have hs : uint.nat s ≤ (maxS - 1) / 2 := by
    have : sint.Z ((W64 (maxS : Int) - W64 1) / W64 2 + W64 1) =
      ((maxS - 1) / 2 + 1 : Nat) := by word
    rw [this] at Hs
    word
  have hok : RCfg.Ok ⟨maxS, uint.nat s, uint.nat a, uint.nat b, uint.nat c⟩ := by
    unfold RCfg.Ok
    refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only <;> word
  have hv : (⟨W64 (maxS : Int), s, a, b, c⟩ :
      _root_.Perennial.rabia.examples.rabianet.Conf) =
      confV ⟨maxS, uint.nat s, uint.nat a, uint.nat b, uint.nat c⟩ := by
    simp only [confV]; congr 1 <;> word
  rw [hv]
  iapply HΦ
  ipureintro; exact hok

set_option goose.wp.extras true in
/-- `conf.encode()` (through `*Conf`): the five bytes `RCfg.enc`. -/
theorem encode.wp_proof (l : Loc) (cf : RCfg) (hc : cf.Ok) :
    {{ (l ↦ confV cf : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType Conf.ty @!! go!"encode")) (Val #()))
    {{ (sl : GoSlice), RET #sl; l ↦ confV cf ∗ sl ↦* cf.enc }} := by
  wp_start as Hl
  wp_auto
  wp_method_call
  wp_auto
  have hw8 : ∀ x : Nat, x < 256 → W8 (uint.Z (W64 (x : Int))) = BitVec.ofNat 8 x := by
    intro x hx; word
  have hok := hc
  have hnb := hc.n_bounds
  simp only [RCfg.Ok] at hok
  rw [hw8 cf.n (by omega), hw8 cf.f (by omega), hw8 cf.batch (by omega), hw8 cf.bms (by omega),
    hw8 cf.blocks (by omega)]
  wp_apply wp_slice_literal (V := w8) (t := go.byte) cf.enc
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  iapply HΦ
  iframe

set_option goose.wp.extras true in
/-- `conf.String()` (through `*Conf`): some string (only logged). -/
theorem String.wp_proof (l : Loc) (cf : RCfg) (hc : cf.Ok) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗ (l ↦ confV cf : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType Conf.ty @!! go!"String")) (Val #()))
    {{ (s : GoString), RET #s; l ↦ confV cf }} := by
  wp_start as Hl
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_digits as %s1 -
  wp_apply wp_digits as %s2 -
  wp_apply batchSize.wp_proof cf hc.2.1
  wp_apply wp_digits as %s3 -
  wp_apply batchMs.wp_proof cf hc.2.2.1
  wp_apply wp_digits as %s4 -
  wp_apply blocks.wp_proof cf hc.2.2.2
  wp_apply wp_digits as %s5 -
  iapply HΦ
  iframe

set_option goose.wp.extras true in
/-- `decode(b, ns)` of a recorded configuration's encoding, for the deployment's number of servers:
the configuration, accepted. -/
theorem decode.wp_proof (b : GoSlice) (dq : DFrac) (cf : RCfg) (hc : cf.Ok) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗ b ↦*{dq} cf.enc }}
      (App (App (Val (@! rabia.examples.rabianet.decode)) (Val #b)) (Val #(W64 maxS)))
    {{ RET (PairV #(confV cf) #true); b ↦*{dq} cf.enc }} := by
  wp_start as Hb
  have hnb := hc.n_bounds
  have hn := hc.n_eq
  obtain ⟨n, f, ba, bm, bl⟩ := cf
  have henc : RCfg.enc ⟨n, f, ba, bm, bl⟩ = [BitVec.ofNat 8 n, BitVec.ofNat 8 f, BitVec.ofNat 8 ba,
    BitVec.ofNat 8 bm, BitVec.ofNat 8 bl] := rfl
  rw [henc]
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hl : sint.Z b.len = 5 := by have := Hbl.1; simp at this; word
  wp_auto
  rw [ite_eq_left (by rw [hl]; decide)]
  wp_apply wp_load_slice_index b _ _ dq (BitVec.ofNat 8 n) (by decide) $$ [$Hb] as Hb
  · ipureintro; rfl
  rw [ite_eq_left (by rw [hl]; decide)]
  wp_apply wp_load_slice_index b _ _ dq (BitVec.ofNat 8 f) (by decide) $$ [$Hb] as Hb
  · ipureintro; rfl
  rw [ite_eq_left (by rw [hl]; decide)]
  wp_apply wp_load_slice_index b _ _ dq (BitVec.ofNat 8 ba) (by decide) $$ [$Hb] as Hb
  · ipureintro; rfl
  rw [ite_eq_left (by rw [hl]; decide)]
  wp_apply wp_load_slice_index b _ _ dq (BitVec.ofNat 8 bm) (by decide) $$ [$Hb] as Hb
  · ipureintro; rfl
  rw [ite_eq_left (by rw [hl]; decide)]
  wp_apply wp_load_slice_index b _ _ dq (BitVec.ofNat 8 bl) (by decide) $$ [$Hb] as Hb
  · ipureintro; rfl
  have hw : ∀ x : Nat, x < 256 → W64 (uint.Z (BitVec.ofNat 8 x)) = W64 x := by
    intro x hx; word
  simp only [RCfg.Ok] at hc
  obtain ⟨⟨-, hf⟩, hba, hbm, hbl⟩ := hc
  simp only at hnb hn hf hba hbm hbl
  have hm : n = maxS := hn
  rw [hw n (by omega), hw f (by omega), hw ba (by omega), hw bm (by omega), hw bl (by omega)]
  subst hm
  simp only [decide_true]
  wp_auto
  have e0 : decide (uint.Z (W64 2 * W64 (f : Int)) < uint.Z (W64 (maxS : Int))) = true := by
    rw [decide_eq_true_eq]; word
  have e1 : decide (uint.Z (W64 (ba : Int)) < uint.Z (W64 4)) = true := by
    rw [decide_eq_true_eq]; word
  have e2 : decide (uint.Z (W64 (bm : Int)) < uint.Z (W64 5)) = true := by
    rw [decide_eq_true_eq]; word
  have e3 : decide (uint.Z (W64 (bl : Int)) < uint.Z (W64 4)) = true := by
    rw [decide_eq_true_eq]; word
  rw [e0]
  wp_auto
  rw [e1]
  wp_auto
  rw [e2]
  wp_auto
  rw [e3]
  simp only [confV]
  iapply HΦ
  iexact Hb

/-- `configure(ps, conf)` (`configure.spec`). -/
theorem configure.wp_proof (D : ConfNetDeps (GF := GF)) : configure.spec (GF := GF) := by
  intro ps cf
  iintro %Φ ⟨#Hpkg, %hc, HC, #Hps⟩ HΦ
  iapply wp_fupd
  wp_apply configure.wp_proofCore D ps cf hc $$ [$Hpkg $HC] as HC
  ipersist HC
  imodintro
  iapply HΦ
  unfold confRO
  isplitr
  · ipureintro; exact hc
  iexists ps
  iframe #

/-- `poll.ErrDeadlineExceeded`'s value, from the driver's initialization. -/
theorem conf_ed_init :
    isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ⊢
      ∃ ed : GoInterface, globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed := by
  iintro #Hpkg
  ihave #Hpoll : (isPkgInit (PROP := IProp GF) pkg_id.internal.poll) $$ []
  · iPkgInit
  iapply github_com.mit_pdos.etcd_grove.examples.net.wire.ed_of_poll $$ Hpoll

/-- `c.Close()` of a connection's end: it returns. -/
theorem wp_closeConn (D : ConfNetDeps (GF := GF)) (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface) :
    {{ net.connAt t cn s a la ra ∗ connIs (Gg := hG.goose_globalGS) cn }}
      (App (Val #(methods (go.GoType.PointerType net.TCPConn.ty) go!"Close" #t)) (Val #()))
    {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ ⟨#Hca, #Hconn⟩ HΦ
  iapply D.close t cn s a la ra (fun _ => iprop(True)) $$ []
  · iframe Hca
    imod close_au cn s $$ Hconn with ⟨%st, %dd, Hst, Hdd, Hcl⟩
    imodintro
    iexists st, dd
    iframe Hst Hdd
    iintro %res %st' %d' %Hd' Hst Hdd
    imod Hcl $$ %res %st' %d' %Hd' Hst Hdd with -
    imodintro
    itrivial
  inext
  iintro %err -
  iapply HΦ; itrivial

set_option goose.wp.extras true in
/-- `sendConf(a, b)` of the recorded configuration's encoding at a configuration address `a`
(`cfgP`/`cfgQ`): it writes (a prefix of) `cf.enc` on a connection to `a`. -/
theorem sendConf.wp_proof (D : ConfNetDeps (GF := GF)) (γ : Names) (a : GoString) (cf : RCfg) (b : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
        addrProto (Gg := hG.goose_globalGS) a (cfgP γ) cfgQ ∗ cfgIs γ.rab cf ∗ b ↦* cf.enc }}
      (App (App (Val (@! rabia.examples.rabianet.sendConf)) (Val #a)) (Val #b))
    {{ (ok : Bool), RET #ok; True }} := by
  wp_start as ⟨#Hproto, #Hcfg, Hb⟩
  ihave %Haok := addrTok_ok a $$ [Hproto]
  · iapply addrProto_tok $$ Hproto
  ihave ⟨%ed, #Hed⟩ := conf_ed_init $$ Hpkg
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  wp_auto
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply D.dial go!"tcp" net.tcpNet_tcp a iprop(True)
      (fun cid => iprop(connEnd (Gg := hG.goose_globalGS) cid false (cfgP γ) cfgQ [] [] ∗
        connFresh (Gg := hG.goose_globalGS) cid false)) $$ []
    as %cv %err (⟨%Herr, %cid, #Hcl, ⟨Hend, -⟩⟩ | ⟨-, %x, -, #Herr⟩)
  · (try iframe HnetPk)
    isplitr
    · ipureintro; exact Haok
    isplit
    · itrivial
    · iapply dial_au a (cfgP γ) cfgQ $$ Hproto
  · subst Herr
    wp_auto
    iunfold connEnd at Hend
    icases Hend with ⟨Hsend, Hrecv⟩
    ihave #Hconn := sendTok_connIs cid false _ _ $$ Hsend
    unfold net.isConn
    icases Hcl with ⟨%t, %la, %ra, %Hct, #Hca⟩
    subst Hct
    wp_auto
    ihave #HP : □ cfgP (GF := GF) γ cid ([] ++ cf.enc) $$ []
    · imodintro; unfold cfgP; iexists cf; iframe Hcfg; ipureintro; exact List.prefix_refl _
    wp_apply D.write t cid false a la ra b cf.enc (DFrac.own 1) ed
        (writeP cid false (cfgP γ) []) $$ [Hb Hsend]
      as %nw %err ⟨%w, %res, Hsend, Hb, %Hw, #HE⟩
    · iframe Hca Hb Hed
      isplitl [Hsend]
      · iapply writeP_init $$ Hsend
      · iapply write_acc cid false (cfgP γ) [] cf.enc $$ HP
    icases net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
    cases res with
    | some k =>
      obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
      wp_auto
      wp_apply wp_closeConn D t cid false a la ra $$ [] as %_ -
      · iframe #
      try wp_auto
      iapply HΦ; itrivial
    | none =>
      have herr := Hne.1 rfl
      subst herr
      wp_auto
      ihave Hsl := slice_array (V := w8) a_ptr 1 _ (by decide) $$ a
      ihave HRL := recvTok_L cid false cfgQ [] $$ Hrecv
      try wp_auto
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
        show (W64 1 - W64 0 : w64) = W64 1 from rfl]
      wp_apply net.wp_connReadFull D.read D.readFullLt t cid false a la ra ed cfgQ [] _ _ $$ [$Hio $Hca $Hed $HRL $Hsl]
        as %n %err ⟨%data, %Hd, Hsl, Hrecv⟩
      obtain ⟨-, hdl, herr⟩ := Hd
      have hz : (zero_val (GoArray w8 1)).arr.length = 1 := rfl
      rw [hz] at hdl herr
      rcases err with e | _
      · dsimp only
        wp_auto
        wp_apply wp_closeConn D t cid false a la ra $$ [] as %_ -
        · iframe #
        try wp_auto
        iapply HΦ; itrivial
      have hl1 : data.length = 1 := herr rfl
      obtain ⟨x, rfl⟩ : ∃ x, data = [x] := by
        rcases data with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp at hl1; exact ⟨x, rfl⟩
      rw [show [x] ++ List.drop [x].length (List.replicate 1 (zero_val w8)) = [x] from rfl]
      icases (ownSlice_elem_acc (V := w8) 0 x _ _ [x] (by decide) rfl) $$ Hsl with ⟨Hx, -⟩
      wp_auto
      ihave Hx : arrayIndexRef w8 (sint.Z (W64 0)) a_ptr ↦ x $$ [Hx]
      · rw [show sint.Z (W64 0) = (0 : Int) from rfl]; unfold sliceIndexRef; iexact Hx
      wp_auto
      wp_if_destruct
      all_goals
        wp_apply wp_closeConn D t cid false a la ra $$ [] as %_ -
        · iframe #
        try wp_auto
        iapply HΦ; itrivial
  · rcases err with e | _
    · wp_auto
      iapply HΦ; itrivial
    · icases net.resErr_netErr _ _ _ _ _ _ _ $$ Herr with %Hne
      exact absurd (Hne.2 (by simp)) (by intro h; obtain ⟨_, h⟩ := h; cases h)

set_option goose.wp.extras true in
/-- `netAddrs(d)` (`netAddrs.spec`). -/
theorem netAddrs.wp_proof : netAddrs.spec (GF := GF) := by
  intro v D
  wp_start as #Hd
  wp_auto
  iunfold rabia_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, -⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  ihave HI : (∃ (k : Nat) (mv : rabia.examples.rabianet.ServerAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.servers.take k).map rabia_dist.ServerAddrs.net ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF)
    $$ [i s «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero, List.map_nil]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.servers.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int)))
      (D.servers.map rabia_dist.ServerAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.net]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.net] (DFrac.own 1)) $$ [Has Hcap Hcsl]
      as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.servers.length := by word
    subst hkl
    rw [List.take_length]
    unfold rabia_dist.Deployment.netAddrs
    iapply HΦ
    iexact Has

set_option goose.wp.extras true in
/-- `serveAddrs(d)` (`serveAddrs.spec`). -/
theorem serveAddrs.wp_proof : serveAddrs.spec (GF := GF) := by
  intro v D
  wp_start as #Hd
  wp_auto
  iunfold rabia_dist.deployRepr at Hd
  icases Hd with ⟨-, #Hc⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  ihave HI : (∃ (k : Nat) (mv : rabia.examples.rabianet.ClientAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.clients.take k).map rabia_dist.ClientAddrs.serve ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
    $$ [i c «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero, List.map_nil]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.clients.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (D.clients.map rabia_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.serve]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.serve] (DFrac.own 1)) $$ [Has Hcap Hcsl]
      as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.clients.length := by word
    subst hkl
    rw [List.take_length]
    unfold rabia_dist.Deployment.serveAddrs
    iapply HΦ
    iexact Has

theorem cliCfgAddr_of {k : Nat} {mm : rabia_dist.ClientAddrs} (h : RbCfg.cfgD.clients[k]? = some mm) :
    mm.conf = cliCfgAddr k := by
  simp [cliCfgAddr, rabia_dist.Deployment.cliCfgAddrs, List.getD, h]

theorem cfgAddr_of {k : Nat} {mm : rabia_dist.ServerAddrs} (h : RbCfg.cfgD.servers[k]? = some mm) :
    mm.conf = cfgAddr k := by
  simp [cfgAddr, rabia_dist.Deployment.cfgAddrs, List.getD, h]

set_option goose.wp.extras true in
/-- `Configure(d, conf)` (`Configure.spec`). -/
theorem Configure.wp_proof (D : ConfNetDeps (GF := GF)) : Configure.spec (GF := GF) := by
  intro γ v cf
  wp_start as ⟨#Hd, #Hsh, #Hcfg⟩
  ihave %hc := cfgIs_ok' γ.rab cf $$ Hcfg
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  iunfold rabia_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls Hlc
  wp_auto
  wp_apply String.wp_proof conf_ptr cf hc $$ [$conf] as %str conf
  wp_apply wp_slice_literal (V := GoInterface) (t := go.any) _
  isplitr
  · ipureintro; rfl
  iintro %ls ⟨Hls, -⟩
  wp_apply D.println _ _ _ (_root_.Perennial.fmt.ArgsWf.cons_string _ _ _root_.Perennial.fmt.ArgsWf.nil)
    $$ [$Hlog $Hls] as -
  -- the client machines
  ihave HI : (∃ (k : Nat) (mv : rabia.examples.rabianet.ClientAddrs),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "conf" ∷ conf_ptr ↦ confV cf ∗
      "%Hk" ∷ ⌜k ≤ RbCfg.cfgD.clients.length⌝ : IProp GF)
    $$ [i c conf]
  · iexists 0, _
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < RbCfg.cfgD.clients.length := by word
    have hc' : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc', _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, RbCfg.cfgD.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (RbCfg.cfgD.clients.map rabia_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    ihave #Hproto : addrProto (Gg := hG.goose_globalGS) mm.conf (cfgP γ) cfgQ $$ []
    · rw [cliCfgAddr_of hmm]; iapply shared_cliCfgProto γ k hk $$ Hsh
    ihave HJ : ("c" ∷ c_ptr ↦ mm.val ∗ "conf" ∷ conf_ptr ↦ confV cf : IProp GF) $$ [c conf]
    · isplitl [c]
      · iexact c
      · iexact conf
    wp_for HJ
    wp_apply encode.wp_proof conf_ptr cf hc $$ [$conf] as %b ⟨conf, Hb⟩
    wp_apply sendConf.wp_proof D γ mm.conf cf b $$ [$Hb] as %ok -
    · iframe #
    rcases ok with _ | _
    · simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
      wp_auto
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
      isplitl [c]
      · iexact c
      · iexact conf
    · simp only [Bool.not_true, intoVal_eq_iff, Bool.false_eq_true, decide_false, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_for_post
      iframe
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      iexists (k + 1), _
      rw [hwk]
      iframe
      ipureintro
      exact hk
  · have hkl : k = RbCfg.cfgD.clients.length := by word
    subst hkl
    -- the servers
    ihave HI : (∃ (k : Nat) (mv : rabia.examples.rabianet.ServerAddrs),
        "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "conf" ∷ conf_ptr ↦ confV cf ∗
        "%Hk" ∷ ⌜k ≤ RbCfg.cfgD.servers.length⌝ : IProp GF)
      $$ [i s conf]
    · iexists 0, _
      iframe
      ipureintro
      omega
    wp_for HI
    wp_if_destruct
    · have hk : k < RbCfg.cfgD.servers.length := by word
      have hc' : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc', _root_.and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨mm, hmm⟩ : ∃ mm, RbCfg.cfgD.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int)))
        (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val) DFrac.discard mm.val h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
      ihave #Hproto : addrProto (Gg := hG.goose_globalGS) mm.conf (cfgP γ) cfgQ $$ []
      · rw [cfgAddr_of hmm]; iapply shared_cfgProto γ k hk $$ Hsh
      ihave HJ : ("s" ∷ s_ptr ↦ mm.val ∗ "conf" ∷ conf_ptr ↦ confV cf : IProp GF) $$ [s conf]
      · isplitl [s]
        · iexact s
        · iexact conf
      wp_for HJ
      wp_apply encode.wp_proof conf_ptr cf hc $$ [$conf] as %b ⟨conf, Hb⟩
      wp_apply sendConf.wp_proof D γ mm.conf cf b $$ [$Hb] as %ok -
      · iframe #
      rcases ok with _ | _
      · simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
        wp_auto
        wp_apply time.wp_Sleep
        wp_for_post
        iframe
        isplitl [s]
        · iexact s
        · iexact conf
      · simp only [Bool.not_true, intoVal_eq_iff, Bool.false_eq_true, decide_false, ↓reduceIte]
        try simp only [_root_.decide_true, ↓reduceIte]
        wp_for_post
        iframe
        have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
          rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
        iexists (k + 1), _
        rw [hwk]
        iframe
        ipureintro
        exact hk
    · try wp_auto
      iapply HΦ
      itrivial

set_option goose.wp.extras true in
/-- `awaitConf(a, ns, ch)` (`awaitConf.spec`). -/
theorem awaitConf.wp_proof (D : ConfNetDeps (GF := GF)) : awaitConf.spec (GF := GF) := by
  intro γ a ch γch
  wp_start as ⟨#Hproto, #Hbag⟩
  ihave %Haok := addrTok_ok a $$ [Hproto]
  · iapply addrProto_tok $$ Hproto
  ihave ⟨%ed, #Hed⟩ := conf_ed_init $$ Hpkg
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  wp_auto
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (net.Listen.spec_addrOk D.listen) go!"tcp" net.tcpNet_tcp a as %lv %err Hres
  · (try iframe HnetPk)
    iframe %Haok
    iapply listen_au $$ Hproto
  ihave HI : (∃ (lv err : GoInterface), "l" ∷ l_ptr ↦ lv ∗ "err" ∷ err_ptr ↦ err ∗
      "Hres" ∷ ((⌜err = interface.nil⌝ ∗ ∃ l, ownListener lv l a) ∨
        ∃ i, ⌜err = interface.ok i⌝) : IProp GF) $$ [l err Hres]
  · iexists lv, err
    iframe
    icases Hres with (⟨%He, %l, #Hl, Hlis, #Hla⟩ | ⟨%x, -, #HE⟩)
    · ileft; iframe %He; iexists l; unfold ownListener; iframe Hl Hlis Hla
    · icases net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
      obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
      iright; iexists _; ipureintro; rfl
  wp_for HI
  icases Hres with (⟨%Heq, %l, Hl⟩ | ⟨%i, %Hne⟩)
  · subst Heq
    wp_auto
    cleanup_bool_decide
    wp_auto
    unfold ownListener
    icases Hl with ⟨#Hli, Hlis, #Hla⟩
    unfold net.isListener
    icases Hli with ⟨%t, %x, %Ht, #Hlt⟩
    subst Ht
    ihave HJ : (∃ fb : Bool, "first" ∷ first_ptr ↦ fb ∗
        "Hlis" ∷ netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true : IProp GF) $$ [first Hlis]
    · iexists true; iframe
    wp_for HJ
    wp_apply (net.Listener.Accept.spec_addrOk D.accept) t l x a
        (fun _ => netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true)
        (fun cn => iprop(netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true ∗
          connEnd (Gg := hG.goose_globalGS) cn true cfgQ (cfgP γ) [] [] ∗
          connFresh (Gg := hG.goose_globalGS) cn true))
        $$ [Hlis]
      as %cv %err (⟨%Herr, %cid, #Hcv, Hlis, Hend, -⟩ | ⟨%kk, Hlis, #Herr⟩)
    · iframe Hlt Hla
      iapply accept_au a (cfgP γ) cfgQ _ l true $$ Hproto Hlis
    · subst Herr
      wp_auto_lc 1
      iunfold connEnd at Hend
      icases Hend with ⟨Hsend, Hrecv⟩
      ihave #Hconn := sendTok_connIs cid true _ _ $$ Hsend
      unfold net.isConn
      icases Hcv with ⟨%tc, %la, %ra, %Hct, #Hca⟩
      subst Hct
      ihave Hsl := slice_array (V := w8) b_ptr 5 _ (by decide) $$ b
      ihave HRL := recvTok_L cid true (cfgP γ) [] $$ Hrecv
      try wp_auto
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
        show (W64 5 - W64 0 : w64) = W64 5 from rfl]
      wp_apply net.wp_connReadFull D.read D.readFullLt tc cid true a la ra ed (cfgP γ) [] _ _ $$ [$Hio $Hca $Hed $HRL $Hsl]
        as %n %err ⟨%data, %Hd, Hsl, Hrecv⟩
      obtain ⟨-, hdl, herr⟩ := Hd
      have hz : (List.replicate 5 (zero_val w8)).length = 5 := rfl
      by_cases hl5 : data.length = 5
      · ihave ⟨Hrecv, Hp⟩ := recvTokL_proto _ _ _ _ $$ Hrecv
        iapply fupd_wp
        imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)) $$ Hlc1 Hp with #Hp
        imodintro
        unfold protoPrefix
        icases Hp with (%Hnil | ⟨%ext, %Hext, #HP⟩)
        · exfalso; simp at Hnil; rw [Hnil] at hl5; simp at hl5
        unfold cfgP
        icases HP with ⟨%cf, #Hcfg, %Hpre⟩
        ihave %Hok := cfgIs_ok' γ.rab cf $$ Hcfg
        have hdata : data = cf.enc := by
          have h1 : data <+: cf.enc := (List.nil_append data ▸ Hext).trans Hpre
          exact List.IsPrefix.eq_of_length h1 (by rw [hl5]; rfl)
        subst hdata
        rw [show List.drop cf.enc.length (List.replicate 5 (zero_val w8)) = [] by
          rw [hl5]; rfl, List.append_nil]
        rcases err with e | _
        · dsimp only
          wp_auto
          wp_apply wp_closeConn D tc cid true a la ra $$ [] as %_ -
          · iframe #
          wp_for_post
          iframe
          iexists fb
          iframe
        wp_auto
        rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
          show (W64 5 - W64 0 : w64) = W64 5 from rfl]
        wp_apply decode.wp_proof _ (DFrac.own 1) cf Hok $$ [$Hsl] as Hsl
        ihave #HQ : □ cfgQ (GF := GF) cid ([] ++ [W8 107]) $$ []
        · imodintro; unfold cfgQ; ipureintro; exact List.prefix_refl _
        rcases fb with _ | _
        all_goals wp_auto
        rotate_left
        · wp_apply wp_bag_send γch ch (confV cf) (confChanP γ) $$ [$Hbag]
          · unfold confChanP; iexists cf; iframe #; ipureintro; rfl
          try wp_auto
          wp_apply wp_slice_literal (V := w8) (t := go.byte) _
          isplitr
          · ipureintro; rfl
          iintro %ls ⟨Hls, -⟩
          try wp_auto
          wp_apply D.write tc cid true a la ra _ [W8 107] (DFrac.own 1) ed
              (writeP cid true cfgQ []) $$ [Hls Hsend] as %nw %err' -
          · iframe Hca Hls Hed
            isplitl [Hsend]
            · iapply writeP_init $$ Hsend
            · iapply write_acc cid true cfgQ [] [W8 107] $$ HQ
          try wp_auto
          wp_apply wp_closeConn D tc cid true a la ra $$ [] as %_ -
          · iframe #
          wp_for_post
          iframe
          iexists _
          iframe
        wp_apply wp_slice_literal (V := w8) (t := go.byte) _
        isplitr
        · ipureintro; rfl
        iintro %ls ⟨Hls, -⟩
        try wp_auto
        wp_apply D.write tc cid true a la ra _ [W8 107] (DFrac.own 1) ed
            (writeP cid true cfgQ []) $$ [Hls Hsend] as %nw %err' -
        · iframe Hca Hls Hed
          isplitl [Hsend]
          · iapply writeP_init $$ Hsend
          · iapply write_acc cid true cfgQ [] [W8 107] $$ HQ
        try wp_auto
        wp_apply wp_closeConn D tc cid true a la ra $$ [] as %_ -
        · iframe #
        wp_for_post
        iframe
        iexists _
        iframe
      · obtain ⟨e, rfl⟩ : ∃ e, err = interface.ok e := by
          rcases err with e | _
          · exact ⟨e, rfl⟩
          · exact absurd (herr rfl) (fun h => hl5 h)
        dsimp only
        wp_auto
        wp_apply wp_closeConn D tc cid true a la ra $$ [] as %_ -
        · iframe #
        wp_for_post
        iframe
        iexists fb
        iframe
    · icases net.resErr_netErr _ _ _ _ _ _ _ $$ Herr with %Hne
      obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
      try wp_auto
      wp_for_post
      iframe
      iexists fb
      iframe
  · subst Hne
    wp_auto
    rw [if_pos (by simp)]
    wp_auto
    wp_apply time.wp_Sleep
    ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · solve_pkg_init
    wp_apply (net.Listen.spec_addrOk D.listen) go!"tcp" net.tcpNet_tcp a as %lv' %err' Hres
    · (try iframe HnetPk)
      iframe %Haok
      iapply listen_au $$ Hproto
    wp_for_post
    iframe
    iexists lv', err'
    iframe
    icases Hres with (⟨%He, %l, #Hl, Hlis, #Hla⟩ | ⟨%x, -, #HE⟩)
    · ileft; iframe %He; iexists l; unfold ownListener; iframe Hl Hlis Hla
    · icases net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne'
      obtain ⟨pe, rfl⟩ := Hne'.2 (by simp)
      iright; iexists _; ipureintro; rfl

set_option goose.wp.extras true in
/-- `waitConf(a, ns)` (`waitConf.spec`). -/
theorem waitConf.wp_proof (D : ConfNetDeps (GF := GF)) : waitConf.spec (GF := GF) := by
  intro γ a
  wp_start as #Hproto
  wp_auto
  wp_apply (chan.wp_make2 (V := _root_.Perennial.rabia.examples.rabianet.Conf) (W64 1)) as %ch %γch
    ⟨#Hch, -, Hcho⟩
  · ipureintro; decide
  iapply fupd_wp
  imod start_bag (confChanP (GF := GF) γ) (.Buffered []) ch γch (by simp) $$ Hch Hcho with #Hbag
  imodintro
  try wp_auto
  wp_apply wp_fork $$ []
  · wp_apply awaitConf.wp_proof D γ a ch γch $$ [] as Hf
    · iframe #
    iexfalso; iexact Hf
  wp_apply wp_bag_receive γch ch (confChanP γ) $$ [$Hbag] as %v Hv
  try wp_auto
  iapply HΦ
  iunfold confChanP at Hv; iexact Hv

end proof

end Perennial.rabia.examples.rabianet



