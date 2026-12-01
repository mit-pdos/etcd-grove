// Package printlog is the driver of the log and fmt printing proofs (#72): a
// program that prints and logs the way etcd, raft, bbolt and the dsverify
// systems do, and panics if a property they rely on fails. Its top-level
// theorem says that Main never panics and never gets stuck.
//
// Main runs in a process whose standard output and standard error are files in
// the root dir, opened by the shell as `>dir/out.log 2>dir/errors.log`: fd 1
// and fd 2 are write-only, at offset 0, on two distinct files.
//
// Each section states one property, exercises it, and panics if it fails.
// Operands and messages are chosen at random where the property allows it.
// Writes to the standard streams may fail (a full disk), so a section checks a
// write's result only when it reports success.
//
// Not exercised: log.Fatal, log.Fatalf and log.Fatalln, which exit the process
// (a safe run under the robustness statement, so a driver must not rely on
// them).
package printlog

import (
	"errors"
	"fmt"
	"log"
	"math/rand"
	"os"
	"sync"
)

// name is a string type with a String method, as etcd's and raft's types have.
type name string

func (n name) String() string { return "name:" + string(n) }

// counted is an operand whose String method counts its calls.
type counted struct {
	mu    sync.Mutex
	calls int
}

func (c *counted) String() string {
	c.mu.Lock()
	c.calls++
	c.mu.Unlock()
	return "counted"
}

func (c *counted) count() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.calls
}

// codeErr is an error type, as callers print errors with %v and %w.
type codeErr struct{ code int }

func (e *codeErr) Error() string { return "code " + decimal(e.code) }

// recorder is an io.Writer that keeps what it is given, one Write per element.
type recorder struct {
	writes [][]byte
}

func (r *recorder) Write(p []byte) (int, error) {
	b := make([]byte, len(p))
	copy(b, p)
	r.writes = append(r.writes, b)
	return len(p), nil
}

func (r *recorder) all() string {
	s := ""
	for _, w := range r.writes {
		s += string(w)
	}
	return s
}

// decimal is n in decimal, written without fmt or strconv, to check fmt by.
func decimal(n int) string {
	if n == 0 {
		return "0"
	}
	neg := n < 0
	u := uint64(n)
	if neg {
		u = uint64(-n)
	}
	s := ""
	for u > 0 {
		s = string(rune('0'+u%10)) + s
		u /= 10
	}
	if neg {
		s = "-" + s
	}
	return s
}

// randWord is a random lowercase word of 1 to 8 letters.
func randWord() string {
	n := 1 + rand.Intn(8)
	b := make([]byte, n)
	for i := range b {
		b[i] = byte('a' + rand.Intn(26))
	}
	return string(b)
}

// Main runs every section, then checks that the standard error file holds the
// last line logged.
func Main(dir string) {
	sprintSection()
	errorfSection()
	fprintSection()
	appendSection()
	stdoutSection()
	stderrSection()
	methodsSection()
	loggerSection()
	stdLoggerSection()
	panicSection()
	concurrentSection()
	stderrFileSection(dir)
}

// fmt.Sprintf, Sprint and Sprintln format integers, strings, booleans, []byte
// and Stringer operands as Go documents.
func sprintSection() {
	n := rand.Intn(1<<31) - 1<<30
	w := randWord()
	if s := fmt.Sprintf("%d|%s|%v", n, w, n); s != decimal(n)+"|"+w+"|"+decimal(n) {
		panic("printlog: Sprintf of an int and a string: " + s)
	}
	if s := fmt.Sprintf("%x %05d %v %%", 255, 42, true); s != "ff 00042 true %" {
		panic("printlog: Sprintf with flags: " + s)
	}
	if s := fmt.Sprintf("%s %x", []byte(w), []byte{1, 171}); s != w+" 01ab" {
		panic("printlog: Sprintf of []byte: " + s)
	}
	if s := fmt.Sprintf("%v %s", name(w), name(w)); s != "name:"+w+" name:"+w {
		panic("printlog: Sprintf of a Stringer: " + s)
	}
	// Sprint adds a space between operands when neither is a string.
	if s := fmt.Sprint(w, 1, 2, w); s != w+"1 2"+w {
		panic("printlog: Sprint: " + s)
	}
	// Sprintln always adds spaces, and a newline.
	if s := fmt.Sprintln(w, 1, true); s != w+" 1 true\n" {
		panic("printlog: Sprintln: " + s)
	}
}

// fmt.Errorf formats its message, and %w wraps its error operand: errors.Is
// and errors.As find it, and errors.Unwrap returns it.
func errorfSection() {
	base := &codeErr{code: rand.Intn(100)}
	err := fmt.Errorf("op %s: %w", "put", base)
	if err.Error() != "op put: "+base.Error() {
		panic("printlog: Errorf's message: " + err.Error())
	}
	if !errors.Is(err, base) || errors.Unwrap(err) != error(base) {
		panic("printlog: Errorf's %w does not wrap")
	}
	var ce *codeErr
	if !errors.As(err, &ce) || ce != base {
		panic("printlog: errors.As does not find the wrapped error")
	}
	// %v of an error formats its Error() and wraps nothing.
	plain := fmt.Errorf("op: %v", base)
	if plain.Error() != "op: "+base.Error() || errors.Unwrap(plain) != nil {
		panic("printlog: Errorf with %v")
	}
}

// fmt.Fprintf, Fprint and Fprintln call the writer's Write once with the
// formatted bytes and return what it returns.
func fprintSection() {
	w := randWord()
	r := &recorder{}
	n, err := fmt.Fprintf(r, "%s=%d\n", w, 7)
	if err != nil || n != len(w)+3 || len(r.writes) != 1 || r.all() != w+"=7\n" {
		panic("printlog: Fprintf")
	}
	r = &recorder{}
	if _, err := fmt.Fprint(r, w, 3); err != nil || len(r.writes) != 1 || r.all() != w+"3" {
		panic("printlog: Fprint")
	}
	r = &recorder{}
	if _, err := fmt.Fprintln(r, w, 3); err != nil || len(r.writes) != 1 || r.all() != w+" 3\n" {
		panic("printlog: Fprintln")
	}
}

// fmt.Appendf and Appendln append the formatted bytes to their argument.
func appendSection() {
	w := randWord()
	b := fmt.Appendf([]byte(w), "-%d", 5)
	if string(b) != w+"-5" {
		panic("printlog: Appendf: " + string(b))
	}
	b = fmt.Appendln(b, "x", 1)
	if string(b) != w+"-5x 1\n" {
		panic("printlog: Appendln: " + string(b))
	}
}

// fmt.Printf and Println write to standard output; a successful write wrote
// all the formatted bytes.
func stdoutSection() {
	w := randWord()
	if n, err := fmt.Printf("printf %s\n", w); err == nil && n != len(w)+8 {
		panic("printlog: Printf succeeded but wrote a different count")
	}
	if n, err := fmt.Println("println", w); err == nil && n != len(w)+9 {
		panic("printlog: Println succeeded but wrote a different count")
	}
	if n, err := os.Stdout.Write([]byte(w + "\n")); err == nil && n != len(w)+1 {
		panic("printlog: os.Stdout.Write succeeded but wrote a different count")
	}
}

// Writes to os.Stderr, directly and with fmt.Fprintln: a successful write
// wrote all the bytes.
func stderrSection() {
	w := randWord()
	if n, err := fmt.Fprintln(os.Stderr, "stderr", w); err == nil && n != len(w)+8 {
		panic("printlog: Fprintln to os.Stderr succeeded but wrote a different count")
	}
	if n, err := os.Stderr.Write([]byte(w + "\n")); err == nil && n != len(w)+1 {
		panic("printlog: os.Stderr.Write succeeded but wrote a different count")
	}
}

// Formatting runs the operands' String methods, once per directive or
// operand: log.Printf and log.Println format their operands too.
func methodsSection() {
	c := &counted{}
	_ = fmt.Sprintf("%v %s", c, c)
	if c.count() != 2 {
		panic("printlog: Sprintf did not call String once per directive")
	}
	log.Printf("printf %v", c)
	if c.count() != 3 {
		panic("printlog: log.Printf did not call String")
	}
	log.Println("println", c)
	if c.count() != 4 {
		panic("printlog: log.Println did not call String")
	}
}

// A Logger from log.New writes each message as one line, with one Write of
// its writer: the prefix, the message, and a newline if the message has none.
// Its prefix, flags and writer are what was last set.
func loggerSection() {
	w := randWord()
	r := &recorder{}
	l := log.New(r, "pfx ", 0)
	l.Printf("%s %d", w, 1)
	l.Println(w, 2)
	l.Print(w)
	if err := l.Output(1, w+"\n"); err != nil {
		panic("printlog: Logger.Output to a writer that does not fail")
	}
	want := "pfx " + w + " 1\n" + "pfx " + w + " 2\n" + "pfx " + w + "\n" + "pfx " + w + "\n"
	if len(r.writes) != 4 || r.all() != want {
		panic("printlog: Logger lines: " + r.all())
	}
	// Lmsgprefix puts the prefix after the header, before the message.
	l.SetFlags(log.Lmsgprefix)
	l.SetPrefix("[" + w + "] ")
	if l.Flags() != log.Lmsgprefix || l.Prefix() != "["+w+"] " {
		panic("printlog: Logger.Flags or Prefix")
	}
	r2 := &recorder{}
	l.SetOutput(r2)
	if l.Writer() != r2 {
		panic("printlog: Logger.Writer")
	}
	l.Printf("m")
	if r2.all() != "["+w+"] m\n" {
		panic("printlog: Logger with Lmsgprefix: " + r2.all())
	}
	// With the standard header and the file name, the line still ends with
	// the message and one newline.
	r3 := &recorder{}
	l3 := log.New(r3, "", log.LstdFlags|log.Lmicroseconds|log.LUTC|log.Lshortfile)
	l3.Println(w)
	s := r3.all()
	if len(r3.writes) != 1 || len(s) < len(w)+1 || s[len(s)-len(w)-1:] != w+"\n" {
		panic("printlog: Logger with a header: " + s)
	}
}

// log.Default is the standard logger: it writes to os.Stderr, and the
// package-level functions use it.
func stdLoggerSection() {
	if log.Default().Writer() != os.Stderr {
		panic("printlog: the standard logger does not write to os.Stderr")
	}
	w := randWord()
	log.Default().Printf("default %s", w)
	log.Default().Println("default", w)
	// Redirect the standard logger, log through the package-level
	// functions, and restore it.
	r := &recorder{}
	log.SetOutput(r)
	log.SetFlags(0)
	log.SetPrefix("std ")
	log.Printf("a %s", w)
	log.Println("b", w)
	log.Print("c ", w)
	if log.Default().Writer() != r || log.Flags() != 0 || log.Prefix() != "std " {
		panic("printlog: the package-level setters")
	}
	if r.all() != "std a "+w+"\n"+"std b "+w+"\n"+"std c "+w+"\n" {
		panic("printlog: the package-level functions: " + r.all())
	}
	log.SetOutput(os.Stderr)
	log.SetFlags(log.LstdFlags)
	log.SetPrefix("")
}

// log.Panicf, Panic and Panicln log the message, then panic with it (as a
// string), as etcd's wait and the paxos kits rely on; a Logger's do the same.
func panicSection() {
	w := randWord()
	r := &recorder{}
	l := log.New(r, "", 0)
	if v := recovered(func() { l.Panicf("bad %s", w) }); v != "bad "+w {
		panic("printlog: Logger.Panicf's panic value")
	}
	if v := recovered(func() { l.Panicln("bad", w) }); v != "bad "+w+"\n" {
		panic("printlog: Logger.Panicln's panic value")
	}
	if r.all() != "bad "+w+"\n"+"bad "+w+"\n" {
		panic("printlog: Logger.Panicf did not log first: " + r.all())
	}
	if v := recovered(func() { log.Panicf("std %s", w) }); v != "std "+w {
		panic("printlog: log.Panicf's panic value")
	}
	if v := recovered(func() { log.Panic("std ", w) }); v != "std "+w {
		panic("printlog: log.Panic's panic value")
	}
}

// recovered runs f and returns the value it panicked with, or nil.
func recovered(f func()) (v any) {
	defer func() { v = recover() }()
	f()
	return nil
}

// Loggers are safe for concurrent use: goroutines logging through one Logger
// each get their line written whole, by one Write; and the standard logger,
// another Logger on os.Stderr and fmt.Fprintf to os.Stderr may run at once.
func concurrentSection() {
	const writers = 4
	r := &recorder{}
	l := log.New(r, "", 0)
	other := log.New(os.Stderr, "other ", log.LstdFlags)
	msgs := make([]string, writers)
	for i := range msgs {
		msgs[i] = randWord()
	}
	var wg sync.WaitGroup
	for i := 0; i < writers; i++ {
		wg.Add(1)
		go func(m string) {
			defer wg.Done()
			l.Println(m)
			log.Println("concurrent", m)
			other.Printf("concurrent %s", m)
			fmt.Fprintf(os.Stderr, "concurrent %s\n", m)
		}(msgs[i])
	}
	wg.Wait()
	if len(r.writes) != writers {
		panic("printlog: concurrent Println lines")
	}
	seen := make([]bool, writers)
	for _, b := range r.writes {
		found := false
		for i, m := range msgs {
			if !seen[i] && string(b) == m+"\n" {
				seen[i] = true
				found = true
				break
			}
		}
		if !found {
			panic("printlog: a torn or unknown concurrent line: " + string(b))
		}
	}
}

// What log writes reaches the standard error file: after a final line, the
// file ends with it (unless a write to standard error failed).
func stderrFileSection(dir string) {
	w := randWord()
	last := "printlog: done " + w + "\n"
	n, err := os.Stderr.Write([]byte(last))
	if err != nil || n != len(last) {
		return
	}
	b, err := os.ReadFile(dir + "/errors.log")
	if err != nil {
		return
	}
	if len(b) < len(last) || string(b[len(b)-len(last):]) != last {
		panic("printlog: the standard error file does not end with the last line")
	}
}
