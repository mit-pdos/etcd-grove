-- The copy for the part `EpaxosStar/` of `Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/wire/Varint.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`epaxos`'s varints (`epaxos/varint.go`): `epaxos.putVarint.wp_proofHolds` (`Varint/PutVarint.lean`)
and `epaxos.readVarint.wp_proofHolds` (`Varint/ReadVarint.lean`), from the internal specs of
`putUvarint` (`Varint/PutUvarint.lean`) and `readUvarint` (`Varint/ReadUvarint.lean`, over
`wp_ReadByte_wf`, `Varint/ReadByte.lean`, and the decoding facts of `Varint/Decode.lean`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Varint.PutVarint
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Varint.ReadVarint
