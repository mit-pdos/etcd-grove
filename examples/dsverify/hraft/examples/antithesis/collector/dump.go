//go:build !goose

package collector

import (
	"bufio"
	"encoding/hex"
	"encoding/json"
	"os"
	"strconv"
	"sync"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

// FileDump is the runner's Dump (not in the verified program): it writes each event as
// Antithesis's collector writes a report (tracekit/driver/trace.rs: one ndjson line, keys sorted,
// with node, boot, seq and k), a command's value in hex (W's), so that TLC reads the stream; and
// it runs the Steps verifier on each line, panicking if it fails.
type FileDump struct {
	mu    sync.Mutex
	file  *os.File
	out   *bufio.Writer
	steps *Steps
	// Lines counts the lines written.
	Lines uint64
}

// NewFileDump writes to path (truncated).
func NewFileDump(path string) (*FileDump, error) {
	f, err := os.Create(path)
	if err != nil {
		return nil, err
	}
	return &FileDump{file: f, out: bufio.NewWriter(f), steps: NewSteps()}, nil
}

// HexValues is ev with every command's value in hex (W's form of an entry).
func HexValues(ev *check.Event) *check.Event {
	c := *ev
	hx := func(es []check.Entry) []check.Entry {
		if es == nil {
			return nil
		}
		out := make([]check.Entry, len(es))
		for i, e := range es {
			out[i] = hexEntry(e)
		}
		return out
	}
	c.Entries = hx(ev.Entries)
	c.Req.Entries = hx(ev.Req.Entries)
	c.Entry = hexEntry(ev.Entry)
	return &c
}

func hexEntry(e check.Entry) check.Entry {
	if e.Type == "command" {
		e.Value = hex.EncodeToString([]byte(e.Value))
	}
	return e
}

// Line is ev's stream line.
func Line(ev *check.Event, gen, seq, k uint64) []byte {
	var o map[string]json.RawMessage
	if err := json.Unmarshal(ndjson.Marshal(HexValues(ev), int(seq), int(k)), &o); err != nil {
		panic(err)
	}
	o["boot"], _ = json.Marshal(strconv.FormatUint(gen, 10))
	b, err := json.Marshal(o)
	if err != nil {
		panic(err)
	}
	return b
}

// Event writes ev's line (the Dump's method).
func (d *FileDump) Event(ev *check.Event, gen, seq, k uint64) {
	d.mu.Lock()
	defer d.mu.Unlock()
	line := Line(ev, gen, seq, k)
	d.out.Write(line)
	d.out.WriteByte('\n')
	if err := d.out.Flush(); err != nil {
		panic("collector: writing the stream: " + err.Error())
	}
	d.Lines++
	if ok, msg := d.steps.Line(line); !ok {
		d.file.Sync()
		panic("collector: " + msg)
	}
}

// Stats is a line on the dump so far.
func (d *FileDump) Stats() string {
	d.mu.Lock()
	defer d.mu.Unlock()
	return strconv.FormatUint(d.Lines, 10) + " lines"
}
