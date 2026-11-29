// Package collector is the collector machine's report service (issue #68, design note §3, Option
// B): every server's tracer (package tracer) sends it each report, numbered (node, gen, seq), and
// waits for its answer. The collector takes the reports into one stream, in the order it accepts
// them, under one lock:
//
//   - a report of a generation older than the node's latest is dropped: a message the node's
//     previous incarnation had in flight when it crashed can arrive after the new incarnation's
//     boot (its write was never made: the tracer makes a write only once its report is
//     acknowledged, and the binding's undo covers the one announced write it did not make);
//   - a node's reports of one generation are accepted strictly in sequence: a report already
//     accepted (a resend, after a lost answer) is acknowledged and dropped; a newer generation
//     starts at its boot, seq 1;
//   - an accepted report gets the stream's index k (from 1), and its node, boot (the generation,
//     a decimal string) and seq fields, as Antithesis's collector writes them
//     (tracekit/driver/trace.rs): one ndjson line, appended to the stream file and passed to the
//     Verifier, which runs the checker live; a verdict other than acceptance panics the collector
//     (the run fails).
//
// A report out of sequence (a gap, or a new generation not starting at its boot) cannot come
// from a tracer, which sends one report at a time and the next only once the last is
// acknowledged: it panics too (a harness bug).
package collector

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"net"
	"net/rpc"
	"os"
	"strconv"
	"sync"

	"github.com/hashicorp/raft/examples/antithesis/tracer"
)

// A Verifier checks the stream one line at a time: ok, or the verdict that stops the run.
type Verifier interface {
	Line(line []byte) (ok bool, msg string)
}

// AcceptAll is the Verifier that accepts every line (until the checker is plugged in: the stream
// file is then the run's output, for TLC).
type AcceptAll struct{}

func (AcceptAll) Line([]byte) (bool, string) { return true, "" }

// node is what the collector knows of one node: its latest generation and the last report
// accepted in it.
type node struct {
	gen uint64
	seq uint64
}

// Service is the collector's net/rpc receiver (registered as "Collector").
type Service struct {
	mu     sync.Mutex
	nodes  map[string]*node
	k      uint64
	out    *bufio.Writer
	file   *os.File
	verify Verifier

	// Counts, for the log.
	Dups, Stale uint64
}

// New is a collector writing its stream to path (truncated), checking it with v.
func New(path string, v Verifier) (*Service, error) {
	f, err := os.Create(path)
	if err != nil {
		return nil, err
	}
	return &Service{nodes: make(map[string]*node), out: bufio.NewWriter(f), file: f, verify: v}, nil
}

// Report takes one report (tracer.Sender's call).
func (s *Service) Report(r *tracer.Report, ack *tracer.Ack) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	n := s.nodes[r.Node]
	if n == nil {
		n = &node{}
		s.nodes[r.Node] = n
	}
	switch {
	case r.Gen < n.gen:
		s.Stale++
		return nil
	case r.Gen == n.gen && r.Seq <= n.seq:
		s.Dups++
		return nil
	case r.Gen == n.gen && r.Seq == n.seq+1 && n.seq > 0:
	case r.Gen > n.gen && r.Seq == 1:
		n.gen = r.Gen
		n.seq = 0
	default:
		panic(fmt.Sprintf("collector: report out of sequence: node %s gen %d seq %d after gen %d seq %d",
			r.Node, r.Gen, r.Seq, n.gen, n.seq))
	}
	line, err := s.line(r)
	if err != nil {
		panic(fmt.Sprintf("collector: bad report from %s gen %d seq %d: %v", r.Node, r.Gen, r.Seq, err))
	}
	n.seq = r.Seq
	s.k++
	s.out.Write(line)
	s.out.WriteByte('\n')
	if err := s.out.Flush(); err != nil {
		panic("collector: writing the stream: " + err.Error())
	}
	if ok, msg := s.verify.Line(line); !ok {
		s.file.Sync()
		panic(fmt.Sprintf("collector: the checker stops at k=%d: %s", s.k, msg))
	}
	ack.Accepted = true
	return nil
}

// line is r's stream line, the event with node, boot, seq and k added (keys sorted, as Go and
// serde_json both write a map).
func (s *Service) line(r *tracer.Report) ([]byte, error) {
	d := json.NewDecoder(bytes.NewReader(r.Ev))
	d.UseNumber()
	var ev map[string]any
	if err := d.Decode(&ev); err != nil {
		return nil, err
	}
	ev["node"] = r.Node
	ev["boot"] = strconv.FormatUint(r.Gen, 10)
	ev["seq"] = r.Seq
	ev["k"] = s.k + 1
	return json.Marshal(ev)
}

// Stats is a line on s so far: lines accepted, duplicates and stale reports dropped.
func Stats(s *Service) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return fmt.Sprintf("%d lines, %d duplicates, %d stale", s.k, s.Dups, s.Stale)
}

// Serve registers s and serves it at addr, forever.
func Serve(addr string, s *Service) error {
	srv := rpc.NewServer()
	if err := srv.RegisterName("Collector", s); err != nil {
		return err
	}
	l, err := net.Listen("tcp", addr)
	if err != nil {
		return err
	}
	srv.Accept(l)
	return nil
}
