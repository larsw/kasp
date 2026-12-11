// Runs the kasp CLI several times inside one JVM and reports the time of every run, so that the
// JIT compiler has warmed up on the later runs. Used by `scripts/benchmark.py --warm N`; run it
// directly in source-launcher mode:
//
//   java -cp kasp/target/kasp-*-cli.jar scripts/Warm.java 10 docs/whitepaper/bench/coloring.lp -c n=1000
//
// Arguments: the number of runs, then the arguments of the kasp command line. Output on
// standard output: a line "TIMES t1 t2 ... tN" (milliseconds per run, measured inside the JVM
// around the CLI's run function, so without JVM start-up, reading the jar and parsing the
// arguments), a line "STATUS s" with the exit status of the last run, and the standard
// output of the last run. A run that did not exit with status 0 makes the harness stop.
import java.io.ByteArrayOutputStream;
import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.List;
import java.util.StringJoiner;

public class Warm {
    public static void main(String[] argv) throws Exception {
        int times = Integer.parseInt(argv[0]);
        List<String> args = Arrays.asList(argv).subList(1, argv.length);
        Class<?> cli = Class.forName("io.kasp.cli.MainKt");
        Object either = cli.getMethod("parseArguments", List.class).invoke(null, args);
        Object command = either.getClass().getMethod("getOrNull").invoke(either);
        if (command == null) {
            System.err.println("warm: bad kasp arguments: " + args);
            System.exit(2);
        }
        var run = Arrays.stream(cli.getMethods()).filter(m -> m.getName().equals("run")).findFirst().orElseThrow();
        PrintStream sink = new PrintStream(OutputStream.nullOutputStream());
        kotlin.jvm.functions.Function0<String> stdin = () -> "";
        StringJoiner millis = new StringJoiner(" ", "TIMES ", "");
        ByteArrayOutputStream last = new ByteArrayOutputStream();
        int status = 0;
        for (int i = 0; i < times; i++) {
            last.reset();
            PrintStream out = new PrintStream(last, false, StandardCharsets.UTF_8);
            long start = System.nanoTime();
            status = (int) run.invoke(null, command, out, System.err, stdin);
            double ms = (System.nanoTime() - start) / 1e6;
            out.flush();
            millis.add(String.format(java.util.Locale.ROOT, "%.3f", ms));
            if (status != 0) break;
        }
        System.out.println(millis);
        System.out.println("STATUS " + status);
        System.out.print(last.toString(StandardCharsets.UTF_8));
    }
}
