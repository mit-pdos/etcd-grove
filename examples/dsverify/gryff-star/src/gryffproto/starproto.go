package gryffproto

// EPaxos*'s recovery messages (Ryabinin, Gotsman, Sutra, "Making Democracy Work: Fixing and
// Simplifying Egalitarian Paxos", OPODIS'25, arXiv 2511.02743, Fig. 5), in the gryff-star fork
// (notes/epaxos-optimized-quorum-plan.md §7.4, §9.2): Validate, ValidateOK and Waiting replace
// TryPreAccept and TryPreAcceptReply. Their codecs follow this package's (little-endian int32s,
// varint lengths).

import (
	"bufio"
	"encoding/binary"
	"io"

	"gryff/src/fastrpc"
	"gryff/src/state"
)

// Validate is Validate(b, id, c, D) (Fig. 5 l. 60): the recovering coordinator's proposal for
// instance Replica.Instance at ballot Ballot, D being (Seq, Deps, Base): Gryff's base is part of
// the attributes (plan §9.2).
type Validate struct {
	LeaderId int32
	Replica  int32
	Instance int32
	Ballot   int32
	Command  []state.Command
	Seq      int32
	Deps     [5]int32
	Base     ValTag
}

// ValidateOK is ValidateOK(b, id, I) (Fig. 5 l. 87): I is the set of (potentially) invalidating
// instances, entry k being instance IReplica[k].IInstance[k] with its status IStatus[k] at the
// acceptor.
type ValidateOK struct {
	AcceptorId int32
	Replica    int32
	Instance   int32
	Ballot     int32
	IReplica   []int32
	IInstance  []int32
	IStatus    []int32
}

// Waiting is Waiting(id, k) (Fig. 5 l. 68): the recovery of instance Replica.Instance waits for
// its potentially invalidating instances, K being |R_max|.
type Waiting struct {
	Replica  int32
	Instance int32
	K        int32
}

func (t *Validate) New() fastrpc.Serializable {
	return new(Validate)
}

func (t *ValidateOK) New() fastrpc.Serializable {
	return new(ValidateOK)
}

func (t *Waiting) New() fastrpc.Serializable {
	return new(Waiting)
}

func (t *Validate) BinarySize() (nbytes int, sizeKnown bool) {
	return 0, false
}

func (t *ValidateOK) BinarySize() (nbytes int, sizeKnown bool) {
	return 0, false
}

func (t *Waiting) BinarySize() (nbytes int, sizeKnown bool) {
	return 12, true
}

func (t *Validate) Marshal(wire io.Writer) {
	var b [24]byte
	var bs []byte
	bs = b[:16]
	tmp32 := t.LeaderId
	bs[0] = byte(tmp32)
	bs[1] = byte(tmp32 >> 8)
	bs[2] = byte(tmp32 >> 16)
	bs[3] = byte(tmp32 >> 24)
	tmp32 = t.Replica
	bs[4] = byte(tmp32)
	bs[5] = byte(tmp32 >> 8)
	bs[6] = byte(tmp32 >> 16)
	bs[7] = byte(tmp32 >> 24)
	tmp32 = t.Instance
	bs[8] = byte(tmp32)
	bs[9] = byte(tmp32 >> 8)
	bs[10] = byte(tmp32 >> 16)
	bs[11] = byte(tmp32 >> 24)
	tmp32 = t.Ballot
	bs[12] = byte(tmp32)
	bs[13] = byte(tmp32 >> 8)
	bs[14] = byte(tmp32 >> 16)
	bs[15] = byte(tmp32 >> 24)
	wire.Write(bs)
	bs = b[:]
	alen1 := int64(len(t.Command))
	if wlen := binary.PutVarint(bs, alen1); wlen >= 0 {
		wire.Write(b[0:wlen])
	}
	for i := int64(0); i < alen1; i++ {
		t.Command[i].Marshal(wire)
	}
	tmp32 = t.Seq
	bs[0] = byte(tmp32)
	bs[1] = byte(tmp32 >> 8)
	bs[2] = byte(tmp32 >> 16)
	bs[3] = byte(tmp32 >> 24)
	tmp32 = t.Deps[0]
	bs[4] = byte(tmp32)
	bs[5] = byte(tmp32 >> 8)
	bs[6] = byte(tmp32 >> 16)
	bs[7] = byte(tmp32 >> 24)
	tmp32 = t.Deps[1]
	bs[8] = byte(tmp32)
	bs[9] = byte(tmp32 >> 8)
	bs[10] = byte(tmp32 >> 16)
	bs[11] = byte(tmp32 >> 24)
	tmp32 = t.Deps[2]
	bs[12] = byte(tmp32)
	bs[13] = byte(tmp32 >> 8)
	bs[14] = byte(tmp32 >> 16)
	bs[15] = byte(tmp32 >> 24)
	tmp32 = t.Deps[3]
	bs[16] = byte(tmp32)
	bs[17] = byte(tmp32 >> 8)
	bs[18] = byte(tmp32 >> 16)
	bs[19] = byte(tmp32 >> 24)
	tmp32 = t.Deps[4]
	bs[20] = byte(tmp32)
	bs[21] = byte(tmp32 >> 8)
	bs[22] = byte(tmp32 >> 16)
	bs[23] = byte(tmp32 >> 24)
	wire.Write(bs)
	t.Base.Marshal(wire)
}

func (t *Validate) Unmarshal(rr io.Reader) error {
	var wire byteReader
	var ok bool
	if wire, ok = rr.(byteReader); !ok {
		wire = bufio.NewReader(rr)
	}
	var b [24]byte
	var bs []byte
	bs = b[:16]
	if _, err := io.ReadAtLeast(wire, bs, 16); err != nil {
		return err
	}
	t.LeaderId = int32((uint32(bs[0]) | (uint32(bs[1]) << 8) | (uint32(bs[2]) << 16) | (uint32(bs[3]) << 24)))
	t.Replica = int32((uint32(bs[4]) | (uint32(bs[5]) << 8) | (uint32(bs[6]) << 16) | (uint32(bs[7]) << 24)))
	t.Instance = int32((uint32(bs[8]) | (uint32(bs[9]) << 8) | (uint32(bs[10]) << 16) | (uint32(bs[11]) << 24)))
	t.Ballot = int32((uint32(bs[12]) | (uint32(bs[13]) << 8) | (uint32(bs[14]) << 16) | (uint32(bs[15]) << 24)))
	alen1, err := binary.ReadVarint(wire)
	if err != nil {
		return err
	}
	t.Command = make([]state.Command, alen1)
	for i := int64(0); i < alen1; i++ {
		if err := t.Command[i].Unmarshal(wire); err != nil { // fix (N2): a nested field's error ends the message
			return err
		}
	}
	bs = b[:24]
	if _, err := io.ReadAtLeast(wire, bs, 24); err != nil {
		return err
	}
	t.Seq = int32((uint32(bs[0]) | (uint32(bs[1]) << 8) | (uint32(bs[2]) << 16) | (uint32(bs[3]) << 24)))
	t.Deps[0] = int32((uint32(bs[4]) | (uint32(bs[5]) << 8) | (uint32(bs[6]) << 16) | (uint32(bs[7]) << 24)))
	t.Deps[1] = int32((uint32(bs[8]) | (uint32(bs[9]) << 8) | (uint32(bs[10]) << 16) | (uint32(bs[11]) << 24)))
	t.Deps[2] = int32((uint32(bs[12]) | (uint32(bs[13]) << 8) | (uint32(bs[14]) << 16) | (uint32(bs[15]) << 24)))
	t.Deps[3] = int32((uint32(bs[16]) | (uint32(bs[17]) << 8) | (uint32(bs[18]) << 16) | (uint32(bs[19]) << 24)))
	t.Deps[4] = int32((uint32(bs[20]) | (uint32(bs[21]) << 8) | (uint32(bs[22]) << 16) | (uint32(bs[23]) << 24)))
	if err := t.Base.Unmarshal(wire); err != nil { // fix (N2): a nested field's error ends the message
		return err
	}
	return nil
}

// marshalInt32s writes a varint length, then each element as a little-endian int32.
func marshalInt32s(wire io.Writer, xs []int32) {
	var b [10]byte
	alen := int64(len(xs))
	if wlen := binary.PutVarint(b[:], alen); wlen >= 0 {
		wire.Write(b[0:wlen])
	}
	for i := int64(0); i < alen; i++ {
		tmp32 := xs[i]
		b[0] = byte(tmp32)
		b[1] = byte(tmp32 >> 8)
		b[2] = byte(tmp32 >> 16)
		b[3] = byte(tmp32 >> 24)
		wire.Write(b[0:4])
	}
}

// unmarshalInt32s reads what marshalInt32s writes; a negative length is an error.
func unmarshalInt32s(wire byteReader) ([]int32, error) {
	alen, err := binary.ReadVarint(wire)
	if err != nil {
		return nil, err
	}
	if alen < 0 {
		return nil, io.ErrUnexpectedEOF
	}
	xs := make([]int32, 0)
	var b [4]byte
	for i := int64(0); i < alen; i++ {
		if _, err := io.ReadAtLeast(wire, b[:], 4); err != nil {
			return nil, err
		}
		xs = append(xs, int32((uint32(b[0]) | (uint32(b[1]) << 8) | (uint32(b[2]) << 16) | (uint32(b[3]) << 24))))
	}
	return xs, nil
}

func (t *ValidateOK) Marshal(wire io.Writer) {
	var b [16]byte
	var bs []byte
	bs = b[:16]
	tmp32 := t.AcceptorId
	bs[0] = byte(tmp32)
	bs[1] = byte(tmp32 >> 8)
	bs[2] = byte(tmp32 >> 16)
	bs[3] = byte(tmp32 >> 24)
	tmp32 = t.Replica
	bs[4] = byte(tmp32)
	bs[5] = byte(tmp32 >> 8)
	bs[6] = byte(tmp32 >> 16)
	bs[7] = byte(tmp32 >> 24)
	tmp32 = t.Instance
	bs[8] = byte(tmp32)
	bs[9] = byte(tmp32 >> 8)
	bs[10] = byte(tmp32 >> 16)
	bs[11] = byte(tmp32 >> 24)
	tmp32 = t.Ballot
	bs[12] = byte(tmp32)
	bs[13] = byte(tmp32 >> 8)
	bs[14] = byte(tmp32 >> 16)
	bs[15] = byte(tmp32 >> 24)
	wire.Write(bs)
	marshalInt32s(wire, t.IReplica)
	marshalInt32s(wire, t.IInstance)
	marshalInt32s(wire, t.IStatus)
}

func (t *ValidateOK) Unmarshal(rr io.Reader) error {
	var wire byteReader
	var ok bool
	if wire, ok = rr.(byteReader); !ok {
		wire = bufio.NewReader(rr)
	}
	var b [16]byte
	var bs []byte
	bs = b[:16]
	if _, err := io.ReadAtLeast(wire, bs, 16); err != nil {
		return err
	}
	t.AcceptorId = int32((uint32(bs[0]) | (uint32(bs[1]) << 8) | (uint32(bs[2]) << 16) | (uint32(bs[3]) << 24)))
	t.Replica = int32((uint32(bs[4]) | (uint32(bs[5]) << 8) | (uint32(bs[6]) << 16) | (uint32(bs[7]) << 24)))
	t.Instance = int32((uint32(bs[8]) | (uint32(bs[9]) << 8) | (uint32(bs[10]) << 16) | (uint32(bs[11]) << 24)))
	t.Ballot = int32((uint32(bs[12]) | (uint32(bs[13]) << 8) | (uint32(bs[14]) << 16) | (uint32(bs[15]) << 24)))
	var err error
	if t.IReplica, err = unmarshalInt32s(wire); err != nil {
		return err
	}
	if t.IInstance, err = unmarshalInt32s(wire); err != nil {
		return err
	}
	if t.IStatus, err = unmarshalInt32s(wire); err != nil {
		return err
	}
	return nil
}

func (t *Waiting) Marshal(wire io.Writer) {
	var b [12]byte
	var bs []byte
	bs = b[:12]
	tmp32 := t.Replica
	bs[0] = byte(tmp32)
	bs[1] = byte(tmp32 >> 8)
	bs[2] = byte(tmp32 >> 16)
	bs[3] = byte(tmp32 >> 24)
	tmp32 = t.Instance
	bs[4] = byte(tmp32)
	bs[5] = byte(tmp32 >> 8)
	bs[6] = byte(tmp32 >> 16)
	bs[7] = byte(tmp32 >> 24)
	tmp32 = t.K
	bs[8] = byte(tmp32)
	bs[9] = byte(tmp32 >> 8)
	bs[10] = byte(tmp32 >> 16)
	bs[11] = byte(tmp32 >> 24)
	wire.Write(bs)
}

func (t *Waiting) Unmarshal(wire io.Reader) error {
	var b [12]byte
	var bs []byte
	bs = b[:12]
	if _, err := io.ReadAtLeast(wire, bs, 12); err != nil {
		return err
	}
	t.Replica = int32((uint32(bs[0]) | (uint32(bs[1]) << 8) | (uint32(bs[2]) << 16) | (uint32(bs[3]) << 24)))
	t.Instance = int32((uint32(bs[4]) | (uint32(bs[5]) << 8) | (uint32(bs[6]) << 16) | (uint32(bs[7]) << 24)))
	t.K = int32((uint32(bs[8]) | (uint32(bs[9]) << 8) | (uint32(bs[10]) << 16) | (uint32(bs[11]) << 24)))
	return nil
}
