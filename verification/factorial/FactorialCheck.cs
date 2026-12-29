using System;
using System.Numerics;
using System.Collections.Generic;

public static class FactorialCheck {
    static long[] f = new long[17];

    static bool Prime(long x) {
        if (x < 2) return false;
        for (long d = 2; d*d <= x; ++d) if (x%d == 0) return false;
        return true;
    }

    static bool Accept(long n) {
        for (int j=2; j<=16 && f[j]<n; ++j) {
            long x=n-f[j];
            if (x==1) continue;
            if (BigInteger.ModPow(3,x,x)!=3%x) return false;
        }
        for (int j=2; j<=16 && f[j]<n; ++j)
            if (n-f[j]!=1 && !Prime(n-f[j])) return false;
        return true;
    }

    public static void Run(int last) {
        if (last<7 || last>16) throw new ArgumentOutOfRangeException();
        f[0]=1;
        for (int j=1; j<=16; ++j) f[j]=j*f[j-1];
        var terms = new List<long>();
        for (long n=3; n<=f[6]; ++n) if (Accept(n)) terms.Add(n);
        for (int k=6; k<last; ++k) {
            // Test the boundary without any sieving.
            for (long n=f[k]+1; n<=f[k]+257; ++n)
                if (Accept(n)) terms.Add(n);
            long low=f[k]+258, high=f[k+1], step=1;
            var residues = new List<long>{0};
            var primes = new List<int>();
            var skip = new List<bool[]>();
            for (int p=2; p<=257; ++p) {
                if (!Prime(p)) continue;
                bool[] bad=new bool[p];
                for (int j=2; j<=k; ++j) bad[f[j]%p]=true;
                if (p<=19) {
                    var next = new List<long>();
                    foreach (long r in residues)
                        for (long t=r; t<step*p; t+=step)
                            if (!bad[t%p]) next.Add(t);
                    step*=p;
                    residues=next;
                } else {
                    skip.Add(bad);
                    primes.Add(p);
                }
            }
            long survivors=0;
            foreach (long r in residues) {
                long start=r+((low-r+step-1)/step)*step;
                for (long n=start; n<=high; n+=step) {
                    int i=0;
                    while (i<primes.Count && !skip[i][n%primes[i]]) ++i;
                    if (i<primes.Count) continue;
                    ++survivors;
                    if (Accept(n)) terms.Add(n);
                }
            }
            Console.WriteLine("{0} through {1}: {2} survivors",low,high,survivors);
        }
        terms.Sort();
        Console.WriteLine("{0} terms",terms.Count);
        Console.WriteLine(String.Join(", ",terms));
    }
}
