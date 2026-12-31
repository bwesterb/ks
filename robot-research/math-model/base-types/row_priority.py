"""Tie breaking for projection searches built from double_pole.cpp."""
from six import replace_once


def order_rows(s):
    # Break ties between equally short unmet rows. Prefer pairs
    # conflicting with many open alternatives and occurring less
    # often in the list of obligations. This only changes the order.
    s = replace_once(s, 'void prepare(const State& h){', '''
int frequency[MAXE];
void prepare(const State& h){''')
    s = replace_once(s, '    n_rows+=rows.size();', '''
    n_rows+=rows.size();
    fill(frequency,frequency+count_edges,0);
    for(auto q:rows)while(!q.empty())frequency[q.take()]++;
    for(int e=0;e<count_edges;e++)frequency[e]=100*frequency[e]/(1+rows.size());''')
    s = replace_once(s, '    int minimum=MAXE+1;', '''
    int minimum=MAXE+1,bestScore=-1024;
    auto priority=[&](int e){
        return (conflict[e]&h.open).size()-frequency[e];
    };''')
    s = replace_once(s, '        if(n<minimum){minimum=n;best=choices;}', '''
        if(n<minimum){minimum=n;best=choices;bestScore=-1024;}
        if(n==minimum && n<=6 && n>1){
            auto d=choices;
            int score=0,lo=MAXE;
            while(!d.empty()){
                int v=priority(d.take());
                lo=min(lo,v);score+=v;
            }
            score+=2*lo;
            if(score>bestScore){bestScore=score;best=choices;}
        }''')
    s = replace_once(s, '        int e=best.take();', '''
        auto q=best;int e=q.take();
        int highest=priority(e);
        while(!q.empty()){
            int f=q.take(),v=priority(f);
            if(v>highest){highest=v;e=f;}
        }
        best.drop(e);''')
    return s
